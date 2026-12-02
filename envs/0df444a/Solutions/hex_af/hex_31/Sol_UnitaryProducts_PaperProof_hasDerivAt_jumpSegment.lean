-- Prove2me | solution 1 for UnitaryProducts.PaperProof.hasDerivAt_jumpSegment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:44:01.54016+00:00
-- url     : https://prove2.me/submissions/2a4ace78-0f93-47e9-b01e-3eaccaf564e5

module
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology InnerProductSpace
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution (A B : 𝕄) (s : ℝ) :
    HasDerivAt (jumpSegment A B) (B - A) s := by
  refine (((((hasDerivAt_id s).const_sub 1).smul_const A).add
    ((hasDerivAt_id s).smul_const B)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp [sub_eq_add_neg, add_comm]
end UnitaryProducts.PaperProof
