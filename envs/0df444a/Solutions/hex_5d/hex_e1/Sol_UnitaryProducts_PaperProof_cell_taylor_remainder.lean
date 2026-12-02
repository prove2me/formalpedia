-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cell_taylor_remainder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:02:03.904266+00:00
-- url     : https://prove2.me/submissions/efefac7b-536f-4c8e-908f-3d9da3579962

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Theorems.hex_0f.hex_97.Thm_UnitaryProducts_Paper_UnitStepsProse_taylor_remainder_eq_integral
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {J : Set ℝ} (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    {K Kd : ℝ → 𝕄}
    (hd : ∀ s ∈ J, HasDerivWithinAt K (Kd s) J s)
    (hc : ContinuousOn Kd J) {τ : ℝ} (hτ : τ ∈ J) :
    K τ - K 0 - τ • Kd 0 = ∫ s in (0 : ℝ)..τ, Kd s - Kd 0 := by
  have hsub : uIcc (0 : ℝ) τ ⊆ J := hJ.uIcc_subset h0 hτ
  have hder (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) τ) := (hd s (hsub hs)).mono hsub
  simpa only [sub_zero] using taylor_remainder_eq_integral hder (hc.mono hsub)
    (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 τ) (right_mem_uIcc : τ ∈ uIcc 0 τ)
end UnitaryProducts.PaperProof
