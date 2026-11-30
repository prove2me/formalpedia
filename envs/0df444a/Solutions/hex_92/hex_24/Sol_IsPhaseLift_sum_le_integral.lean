-- Prove2me | solution 1 for IsPhaseLift.sum_le_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:15.866756+00:00
-- url     : https://prove2.me/submissions/fac35e5b-2b34-4c6c-b4f5-2dcc260bceec

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_5e.hex_29.Thm_lipschitzWith_kyFan_toReal
public import Theorems.hex_c3.hex_bf.Thm_sum_re_inner_le_kyFan
public import Theorems.hex_d6.hex_ef.Thm_sub_le_integral_of_rderiv

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}
namespace IsPhaseLift
theorem _root_.solution (hn : finrank ℂ F = n) {V A : ℝ → F →L[ℂ] F} {b : ℝ}
    (hb : 0 ≤ b) {lam : Fin n → ℝ → ℝ} (hl : IsPhaseLift V A b lam)
    (hApos : ∀ t ∈ Icc 0 b, ∀ x, 0 ≤ RCLike.re ⟪x, A t x⟫_ℂ)
    (hAc : ContinuousOn A (Icc 0 b)) (J : Finset (Fin n)) :
    ∑ k ∈ J, lam k b ≤ ∫ t in (0 : ℝ)..b, (kyFan J.card (A t)).toReal := by
  haveI : Nonempty (OrthonormalBasis (Fin n) ℂ F) :=
    ⟨(stdOrthonormalBasis ℂ F).reindex (finCongr hn)⟩
  choose! u hu using hl.2.2.2
  have := sub_le_integral_of_rderiv hb (f := fun t => ∑ k ∈ J, lam k t)
    (f' := fun t => ∑ k ∈ J, RCLike.re ⟪u t k, A t (u t k)⟫_ℂ)
    (continuousOn_finset_sum _ fun k _ => hl.2.1 k)
    (fun t ht => HasDerivWithinAt.fun_sum fun k _ => hu t ht k)
    ((lipschitzWith_kyFan_toReal _).continuous.comp_continuousOn hAc)
    (fun t ht => sum_re_inner_le_kyFan (hApos t (Ico_subset_Icc_self ht)) (u t).orthonormal J)
  simpa [hl.1] using this
end IsPhaseLift
