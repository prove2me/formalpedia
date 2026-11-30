-- Prove2me | solution 1 for SNumbers.norm_comp_le_norm_mul_deviationFromSubspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T05:17:21.951496+00:00
-- url     : https://prove2.me/submissions/dbe03255-6b11-4f2e-944e-61df4edc052d

module
public import Definitions.hex_c5.hex_c4.Def_SNumbers_Hilbert
public import Definitions.hex_26.hex_db.Def_SNumbers_Uniqueness
public import Definitions.hex_ab.hex_cb.Def_SNumbers_Bernstein
public import Definitions.hex_ea.hex_a1.Def_SNumbers_Gelfand
public import Definitions.hex_14.hex_0c.Def_SNumbers_Kolmogorov
public import Definitions.hex_fc.hex_99.Def_SNumbers_SingularValuesFinDim
public import Definitions.hex_ce.hex_de.Def_BasicResults_GarlingGordon
public import Definitions.hex_4b.hex_d9.Def_BasicResults_KadetsSnobar
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Definitions.hex_89.hex_07.Def_SNumbers_Inequalities
public import Theorems.hex_0d.hex_3b.Thm_Submodule_liftQL_mkQL
public import Theorems.hex_c4.hex_60.Thm_Submodule_norm_liftQL_le
attribute [local simp] Submodule.liftQL_mkQL



set_option autoImplicit true
@[expose] public section
public section
universe u
open ContinuousLinearMap
open SNumbers
variable {𝕜 : Type u} [RCLike 𝕜]
variable {X Y : Type u}
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [CompleteSpace X] [CompleteSpace Y]
omit [CompleteSpace X] [CompleteSpace Y]
namespace SNumbers
theorem _root_.solution {S : X →L[𝕜] Y}
    {V : Submodule 𝕜 Y} {R : Y →L[𝕜] Y}
    (hR : V ≤ LinearMap.ker (R : Y →ₗ[𝕜] Y)) :
    ‖R.comp S‖ ≤ ‖R‖ * deviationFromSubspace S V := by
  -- `R = (V.liftQL R hR) ∘ π_V`, so `R ∘ S = (V.liftQL R hR) ∘ (π_V ∘ S)`.
  have hfac : R.comp S = (V.liftQL R hR).comp (V.mkQL.comp S) := by
    ext x
    show R (S x) = V.liftQL R hR (V.mkQL (S x))
    rw [Submodule.liftQL_mkQL]
  rw [hfac]
  calc ‖(V.liftQL R hR).comp (V.mkQL.comp S)‖
      ≤ ‖V.liftQL R hR‖ * ‖V.mkQL.comp S‖ := opNorm_comp_le _ _
    _ ≤ ‖R‖ * ‖V.mkQL.comp S‖ :=
        mul_le_mul_of_nonneg_right (V.norm_liftQL_le R hR) (norm_nonneg _)
    _ = ‖R‖ * deviationFromSubspace S V := rfl
end SNumbers
