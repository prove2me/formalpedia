-- Prove2me | solution 1 for EntanglementCost.reading_bit
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-13T17:34:30.764403+00:00
-- url     : https://prove2.me/submissions/39f1f893-bffd-45fa-9829-6e3ca23d567c

import Definitions.hex_5f.hex_97.Def_ECProfiles
import Theorems.hex_8f.hex_aa.Thm_EntanglementCost_nearly_maximal

/- EntanglementCost.Measurement -/
section
/-! Padding the lower-cost branch with a pure state equalizes the conditional costs. -/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy ProductState Filter

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem cost_eq_of_pack {ρ : DensityMatrix (A × B)} {σ : DensityMatrix (C × D)}
    (h : pack ρ = pack σ) : cost ρ = cost σ := by
  have ht := rate ρ
  rw [h] at ht
  exact tendsto_nhds_unique ht (rate σ)

theorem common_space (ρ : DensityMatrix (A × B)) (σ : DensityMatrix (C × D)) :
    ∃ α β : DensityMatrix ((A × C) × (B × D)),
      cost α = cost ρ ∧ cost β = cost σ ∧ formation (joint α β) = formation (joint ρ σ) := by
  obtain ⟨r,hr,he⟩ := blank ρ
  obtain ⟨s,hs,hf⟩ := blank σ
  refine ⟨joint ρ s, joint r σ, ?_, ?_, ?_⟩
  · rw [padded_cost _ hs, hf, zero_div, add_zero]
  · rw [cost_eq_of_pack (ρ := joint r σ) (σ := joint σ r) (by
      rw [pack_joint, pack_joint, add_comm]), padded_cost _ hr, he, zero_div, add_zero]
  · have hp : pack (joint (joint ρ s) (joint r σ)) =
        pack (joint (joint (joint ρ σ) r) s) := by
      simp only [pack_joint]
      ac_rfl
    rw [← entropy_pack, hp, entropy_pack, formation_padded _ hs, formation_padded _ hr, he, hf]
    simp

theorem append_common (ρ σ : DensityMatrix (A × B))
    (ψ χ : DensityMatrix (C × D)) (hp : IsPure ψ) (hq : IsPure χ) :
    formation (joint (joint ρ ψ) (joint σ χ)) =
      formation (joint ρ σ) + (alice ψ).vonNeumann / Real.log 2 +
      (alice χ).vonNeumann / Real.log 2 := by
  have he : pack (joint (joint ρ ψ) (joint σ χ)) =
      pack (joint (joint (joint ρ σ) ψ) χ) := by simp only [pack_joint]; ac_rfl
  rw [← entropy_pack, he, entropy_pack, formation_padded _ hq, formation_padded _ hp]

private theorem bounded_by_size (ρ : DensityMatrix (A × B)) (k : ℕ)
    (h : Fintype.card (A × B) ≤ 2^k) : cost ρ ≤ k := by
  have hb := (rank_pos ρ).trans_le (Matrix.rank_le_card_width _)
  rw [Fintype.card_prod] at hb h
  exact cost_le_qubits (bundle ρ) k ((Nat.le_mul_of_pos_right _
    (Nat.pos_of_ne_zero (fun hz => by rw [hz,mul_zero] at hb; omega))).trans h)

theorem equal_branches (ρ σ : DensityMatrix (A × B)) (k : ℕ)
    (h : Fintype.card (A × B) ≤ 2^k) :
    ∃ ω : BitState, ω.dim ≤ 2^(3*k+1) ∧ cost ω.left = cost ω.right ∧
      (cost ρ + cost σ - formation (joint ρ σ))/2 ≤ cost ω.left - cost ω.input := by
  let a := cost ρ
  let b := cost σ
  have hm : max a b ≤ k := max_le (bounded_by_size ρ k h) (bounded_by_size σ k h)
  obtain ⟨ψ,hψ,hx⟩ := pure_qubits k (max a b-a) (sub_nonneg.mpr (le_max_left _ _))
    (sub_le_self _ (cost_nonneg ρ) |>.trans hm)
  obtain ⟨χ,hχ,hy⟩ := pure_qubits k (max a b-b) (sub_nonneg.mpr (le_max_right _ _))
    (sub_le_self _ (cost_nonneg σ) |>.trans hm)
  let ω : BitState := ⟨_,_,joint ρ ψ,joint σ χ⟩
  have hx' : cost ω.left = max a b := by
    change cost (joint ρ ψ) = _
    rw [padded_cost _ hψ, hx]
    change a + _ = _
    ring
  refine ⟨ω, ?_, ?_, ?_⟩
  · change 2 * Fintype.card ((A × Fin (2^k)) × (B × Fin (2^k))) ≤ _
    rw [Fintype.card_congr (Equiv.prodProdProdComm A (Fin (2^k)) B (Fin (2^k))),
      Fintype.card_prod, Fintype.card_prod (α := Fin (2^k)), Fintype.card_fin]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)).trans_eq ?_
    rw [← pow_add, ← pow_add, ← pow_succ', show k+(k+k)+1 = 3*k+1 by omega]
  · rw [hx']
    change _ = cost (joint σ χ)
    rw [padded_cost _ hχ,hy]
    change _ = b + _
    ring
  · have hu := flagged_upper (joint ρ ψ) (joint σ χ)
    rw [append_common _ _ _ _ hψ hχ, hx, hy] at hu
    rw [hx']
    change (a+b-formation (joint ρ σ))/2 ≤ max a b - cost (flagged (joint ρ ψ) (joint σ χ))
    linarith only [hu]

end EntanglementCost
end
end

open EntanglementCost Nonadditivity

theorem solution (p : ℕ) [Fact p.Prime] (big : 336 ≤ Real.log (p : ℝ)) :
    ∃ K H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ ω : BitState,
      ω.dim ≤ 2^(K*H) ∧ cost ω.left = cost ω.right ∧
      (2 * (H : ℝ))/(4*p) ≤ min (cost ω.left) (cost ω.right) - cost ω.input := by
  obtain ⟨ρ,σ,K,c,hc,h,_⟩ := EntanglementCost.nearly_maximal
  obtain ⟨n,hn⟩ := exists_nat_gt (5 / c)
  have hn' : 5 < c * n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp hn
  refine ⟨3 * (2*K*(2*n+6)) + 1, 1, ?_⟩
  intro H hH
  let k := n * H
  let b := 2*k+6
  obtain ⟨_,_,hd,hd',hl,_,_,_,_,hg,hnum⟩ := h k
  obtain ⟨α,β,he,hf,hj⟩ := common_space (ρ k).state (σ k).state
  have dim : Fintype.card (((ρ k).A × (σ k).A) × ((ρ k).B × (σ k).B)) ≤ 2^(2*K*b) := by
    rw [Fintype.card_congr (Equiv.prodProdProdComm (ρ k).A (σ k).A (ρ k).B (σ k).B),
      Fintype.card_prod,show 2*K*b = K*b+K*b by ring,pow_add]
    exact Nat.mul_le_mul hd hd'
  obtain ⟨ω,hw,heq,hgain⟩ := equal_branches α β _ dim
  rw [he,hf,hj] at hgain
  refine ⟨ω,hw.trans (Nat.pow_le_pow_right (by decide) ?_),heq,?_⟩
  · have hb : b ≤ (2*n+6)*H := by unfold b k; rw [add_mul,mul_assoc]; omega
    rw [add_mul,one_mul,mul_assoc 3,mul_assoc (2*K)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)) hH
  · have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
    have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
    have hh : 2 * (H:ℝ) / (4*p) ≤ H / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < (4:ℝ)*p)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) H)]
    have low : 10 * (H:ℝ) ≤ cost (ρ k).state := by
      refine le_trans ?_ hl
      unfold k
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right hn'.le (Nat.cast_nonneg (α:=ℝ) H),hc]
    rw [← heq,min_self]
    linarith only [formation_le_oneShot (joint (ρ k).state (σ k).state),hg,hnum,hgain,low,hH',hh]
