-- Prove2me | solution 1 for P2M_IsPhaseLift_strictMonoOn__42566f9f4bb1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:59.782403+00:00
-- url     : https://prove2.me/submissions/dae8adec-70a3-4fbd-8bc2-b81f5c1d7c1d

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_12.hex_c8.Thm_strictMonoOn_of_rderiv_pos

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
    {lam : Fin n → ℝ → ℝ} (hl : IsPhaseLift V A b lam)
    (hApos : ∀ t ∈ Icc 0 b, ∀ x, 0 ≤ RCLike.re ⟪x, A t x⟫_ℂ)
    (hAsp : ∀ t ∈ Ioo 0 b, ∀ x, x ≠ 0 → 0 < RCLike.re ⟪x, A t x⟫_ℂ) (k : Fin n) :
    StrictMonoOn (lam k) (Icc 0 b) := by
  haveI : Nonempty (OrthonormalBasis (Fin n) ℂ F) :=
    ⟨(stdOrthonormalBasis ℂ F).reindex (finCongr hn)⟩
  choose! u hu using hl.2.2.2
  exact strictMonoOn_of_rderiv_pos (hl.2.1 k) (fun t ht => hu t ht k)
    (fun t ht => hApos t (Ico_subset_Icc_self ht) _)
    (fun t ht => hAsp t ht _ ((u t).orthonormal.ne_zero k))
end IsPhaseLift
