-- Prove2me | solution 1 for ProperEqExtensive.Sec5.efg_km_symbolic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:29:31.542175+00:00
-- url     : https://prove2.me/submissions/8bc269b2-4f9f-4d1e-b55b-0a7c32999adf

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_02.hex_56.Thm_ProperEqExtensive_Sec5_km_symbolic_proper
import Theorems.hex_92.hex_c7.Thm_ProperEqExtensive_T57_exists_nfProperEq

namespace ProperEqExtensive.EKS

open ProperEqExtensive NFGame Classical Filter Topology

theorem pure_nonempty (Γ : EFG) (i : Fin Γ.n) : Nonempty (↥(Γ.toVGame.V i)) := by
  obtain ⟨x, π, hπ, -⟩ := ProperEqExtensive.T57.exists_nfProperEq Γ
  obtain ⟨πt, εt, -, -, -, hp⟩ := hπ
  have h := ((hp 0 i).1).2
  by_contra hne
  rw [not_nonempty_iff] at hne
  haveI : IsEmpty ↥(Γ.toVGame.V i) := hne
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h
  exact zero_ne_one h

lemma geo_lim {m : ℕ} (hm : 0 < m) (εt : ℕ → ℝ) (hε : Tendsto εt atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun t => εt t ^ n / ∑ k : Fin m, εt t ^ (k : ℕ)) atTop
      (𝓝 (if n = 0 then 1 else 0)) := by
  have h1 : Tendsto (fun t => εt t ^ n) atTop (𝓝 ((0 : ℝ) ^ n)) := hε.pow n
  have h2 : Tendsto (fun t => ∑ k : Fin m, εt t ^ (k : ℕ)) atTop
      (𝓝 (∑ k : Fin m, (0 : ℝ) ^ (k : ℕ))) :=
    tendsto_finset_sum _ (fun k _ => hε.pow _)
  have hs : ∑ k : Fin m, (0 : ℝ) ^ (k : ℕ) = 1 := by
    rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  rw [hs] at h2
  have := h1.div h2 one_ne_zero
  rw [div_one] at this
  have e : (if n = 0 then (1 : ℝ) else 0) = 0 ^ n := by split_ifs with h <;> simp [h]
  rw [e]; exact this

theorem main (Γ : EFG) (hpot : Γ.IsPotential) :
    ∃ (r : ∀ i, ↥(Γ.toVGame.V i) ≃ Fin (Fintype.card ↥(Γ.toVGame.V i))) (ε₀ : ℝ), 0 < ε₀ ∧
      (∀ ε : ℝ, 0 < ε → ε < ε₀ → Γ.toVGame.toNF.IsEpsProperEq ε
        (fun j (a : ↥(Γ.toVGame.V j)) => ε ^ (r j a : ℕ) /
          ∑ k : Fin (Fintype.card ↥(Γ.toVGame.V j)), ε ^ (k : ℕ))) ∧
      ∃ s : ∀ i, ↥(Γ.toVGame.V i), (∀ i, (r i (s i) : ℕ) = 0) ∧
        Γ.IsNFProperEqPoint (fun i => (s i : Fin (Γ.T i).m → ℝ)) := by
  haveI : ∀ i, Nonempty ↥(Γ.toVGame.V i) := pure_nonempty Γ
  obtain ⟨Φ, hΦ⟩ := hpot
  have hdec : (fun a b => Classical.propDecidable (a = b)) = instDecidableEqFin Γ.n := by
    funext x y; exact Subsingleton.elim _ _
  obtain ⟨r, ε₀, hε₀, hprop⟩ := ProperEqExtensive.Sec5.km_symbolic_proper Γ.toVGame.toNF Φ
    (fun i s a => by rw [hdec]; exact hΦ i s a)
  let s : ∀ i, ↥(Γ.toVGame.V i) := fun i => (r i).symm ⟨0, Fintype.card_pos⟩
  refine ⟨r, ε₀, hε₀, hprop, s, fun i => by simp [s], fun i => pureMixed (s i), ?_, fun i => ?_⟩
  · set εt : ℕ → ℝ := fun t => ε₀ / ((t : ℝ) + 2) with hεt
    have hεpos : ∀ t, 0 < εt t := fun t => by simp only [hεt]; positivity
    have hεlt : ∀ t, εt t < ε₀ := by
      intro t; simp only [hεt]
      rw [div_lt_iff₀ (by positivity)]
      have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
      nlinarith
    have hlim : Tendsto εt atTop (𝓝 0) := by
      have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).const_mul ε₀
      rw [mul_zero] at h
      refine h.congr (fun t => ?_)
      simp only [Function.comp, hεt]; push_cast; ring
    refine ⟨fun t j (a : ↥(Γ.toVGame.V j)) => εt t ^ (r j a : ℕ) /
        ∑ k : Fin (Fintype.card ↥(Γ.toVGame.V j)), εt t ^ (k : ℕ),
      εt, hεpos, hlim, ?_, fun t => hprop (εt t) (hεpos t) (hεlt t)⟩
    rw [tendsto_pi_nhds]; intro j
    rw [tendsto_pi_nhds]; intro a
    have := geo_lim (Fintype.card_pos (α := ↥(Γ.toVGame.V j))) εt hlim (r j a : ℕ)
    convert this using 2
    simp only [pureMixed, s]
    have hiff : (a = (r j).symm ⟨0, Fintype.card_pos⟩) ↔ ((r j a : ℕ) = 0) := by
      constructor
      · rintro rfl; simp
      · intro h; rw [Equiv.eq_symm_apply]; exact Fin.ext h
    by_cases h : (r j a : ℕ) = 0
    · rw [if_pos (hiff.2 h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
  · unfold VGame.expect pureMixed
    rw [Finset.sum_eq_single (s i)]
    · simp
    · intro b _ hb; simp [hb]
    · simp

end ProperEqExtensive.EKS

open ProperEqExtensive Classical in
theorem solution (Γ : EFG) (hpot : Γ.IsPotential) :
    ∃ (r : ∀ i, ↥(Γ.toVGame.V i) ≃ Fin (Fintype.card ↥(Γ.toVGame.V i))) (ε₀ : ℝ), 0 < ε₀ ∧
      (∀ ε : ℝ, 0 < ε → ε < ε₀ → Γ.toVGame.toNF.IsEpsProperEq ε
        (fun j (a : ↥(Γ.toVGame.V j)) => ε ^ (r j a : ℕ) /
          ∑ k : Fin (Fintype.card ↥(Γ.toVGame.V j)), ε ^ (k : ℕ))) ∧
      ∃ s : ∀ i, ↥(Γ.toVGame.V i), (∀ i, (r i (s i) : ℕ) = 0) ∧
        Γ.IsNFProperEqPoint (fun i => (s i : Fin (Γ.T i).m → ℝ)) :=
  ProperEqExtensive.EKS.main Γ hpot
