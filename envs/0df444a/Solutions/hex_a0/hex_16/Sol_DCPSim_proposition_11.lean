-- Prove2me | solution 1 for DCPSim.proposition_11
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:38:13.153422+00:00
-- url     : https://prove2.me/submissions/65470ef0-e2e7-449d-8d34-602d63499581

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly
import Definitions.hex_65.hex_5c.Def_DCPSim_State3PP

open DCPSim

namespace P2M_a0167d79

lemma omega8_prim : IsPrimitiveRoot ω8 8 := by
  have h := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have e : ω8 = Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) := by
    unfold ω8
    congr 1
    push_cast
    ring
  rw [e]
  exact h

lemma w8_add (a b : ZMod 8) : w8 (a + b) = w8 a * w8 b := by
  unfold w8
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ omega8_prim.pow_eq_one).symm

lemma w8_inj {a b : ZMod 8} (h : w8 a = w8 b) : a = b := by
  unfold w8 at h
  exact ZMod.val_injective 8 (omega8_prim.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

lemma add_self_bits {n : ℕ} (z : Bits n) : z + z = 0 := by
  funext i
  have h : ∀ t : ZMod 2, t + t = 0 := by decide
  simpa using h (z i)

lemma Xs_mulVec {n : ℕ} (m : Bits n) (ψ : Bits n → ℂ) (y : Bits n) :
    (Xs m).mulVec ψ y = ψ (y + m) := by
  unfold Xs
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (y + m)]
  · have h : y = y + m + m := by rw [add_assoc, add_self_bits, add_zero]
    rw [if_pos h, one_mul]
  · intro x _ hx
    have h : ¬ y = x + m := by
      intro h
      apply hx
      rw [h, add_assoc, add_self_bits, add_zero]
    rw [if_neg h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end P2M_a0167d79

open P2M_a0167d79

/-- arXiv:2610.06811v1, Proposition 11, p. 15. Let `ψ` be a 3PP state, up to global phase
`|S|^{-1/2}∑_{x ∈ S} ω₈^{q(x)}|x⟩` with `S = x₀ ⊕ V`, let `G` be a DCP-stabilizer group of `ψ`, and
let `g = δ* X(e_a) ∈ G` with `δ*` diagonal, `δ*|x⟩ = ω₈^{E(x)}|x⟩`. Then for every `x ∈ S`,
`Δ_{e_a}q(x) = E(x ⊕ e_a) = −E(x) (mod 8)`. -/
theorem solution {n : ℕ} (ψ : Bits n → ℂ) (S : AffineSubspace (ZMod 2) (Bits n))
    (q : Bits n → ZMod 8) (hrep : IsPPRep ψ S q) (G : Subgroup (Mat n)ˣ)
    (hG : IsDCPStabGroup G ψ) (a : Fin n) (E : Bits n → ZMod 8) (g : (Mat n)ˣ) (hg : g ∈ G)
    (hgform : (g : Mat n) = Matrix.diagonal (fun x => w8 (E x)) * Xs (eb a)) :
    ∀ x ∈ S, dderiv (eb a) q x = E (x + eb a) ∧ dderiv (eb a) q x = -E x := by
  obtain ⟨hne, _, θ, hψ⟩ := hrep
  have hψmem : ψ ∈ FixG G := by
    rw [hG.2]
    exact Submodule.mem_span_singleton_self ψ
  have hfix : (g : Mat n).mulVec ψ = ψ := hψmem _ ⟨g, hg, rfl⟩
  have hpt : ∀ y, w8 (E y) * ψ (y + eb a) = ψ y := by
    intro y
    have h := congrFun hfix y
    rw [hgform, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Xs_mulVec] at h
    exact h
  have hK : ∃ K : ℂ, K ≠ 0 ∧ (∀ y ∈ S, ψ y = K * w8 (q y)) ∧ (∀ y, y ∉ S → ψ y = 0) := by
    refine ⟨Complex.exp (θ * Complex.I) *
      ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ))⁻¹ : ℂ), ?_, ?_, ?_⟩
    · apply mul_ne_zero (Complex.exp_ne_zero _)
      have hpos : 0 < (S : Set (Bits n)).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
      have hsq : (0 : ℝ) < Real.sqrt ((S : Set (Bits n)).ncard : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast hpos)
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hsq.ne')
    · intro y hy
      rw [hψ, Pi.smul_apply, smul_eq_mul, ppVec,
        Set.indicator_of_mem (show y ∈ (S : Set (Bits n)) from hy), mul_assoc]
    · intro y hy
      rw [hψ, Pi.smul_apply, smul_eq_mul, ppVec,
        Set.indicator_of_notMem (show y ∉ (S : Set (Bits n)) from hy), mul_zero]
  obtain ⟨K, hK0, hin, hout⟩ := hK
  have key : ∀ y ∈ S, y + eb a ∈ S ∧ E y + q (y + eb a) = q y := by
    intro y hy
    have h1 := hpt y
    have hy0 : ψ y ≠ 0 := by
      rw [hin y hy]
      exact mul_ne_zero hK0 (pow_ne_zero _ (Complex.exp_ne_zero _))
    have hS : y + eb a ∈ S := by
      by_contra hns
      apply hy0
      rw [← h1, hout _ hns, mul_zero]
    refine ⟨hS, ?_⟩
    rw [hin _ hS, hin _ hy] at h1
    apply w8_inj
    rw [w8_add]
    apply mul_left_cancel₀ hK0
    linear_combination h1
  intro x hx
  obtain ⟨hx1, hx2⟩ := key x hx
  obtain ⟨_, hx3⟩ := key (x + eb a) hx1
  have hxx : x + eb a + eb a = x := by rw [add_assoc, add_self_bits, add_zero]
  rw [hxx] at hx3
  unfold dderiv
  constructor
  · linear_combination -hx3
  · linear_combination hx2
