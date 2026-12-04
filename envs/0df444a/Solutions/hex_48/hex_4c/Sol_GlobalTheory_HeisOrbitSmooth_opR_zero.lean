-- Prove2me | solution 1 for GlobalTheory.HeisOrbitSmooth.opR_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:41:34.368135+00:00
-- url     : https://prove2.me/submissions/7ec5d516-c95b-4559-bd08-7c706538503a

import Mathlib
import Definitions.hex_57.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DOpDef
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffOfContinuousOneParameter
import Definitions.hex_84.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOrbitCoefficientSmooth
import Theorems.hex_fd.hex_56.Thm_GlobalTheory_HeisOrbitSmooth_archCo_lift
import Theorems.hex_3c.hex_8f.Thm_GlobalTheory_HeisOrbitSmooth_mat_one
import Theorems.hex_c1.hex_34.Thm_GlobalTheory_HeisOrbitSmooth_opL_apply
import Theorems.hex_a7.hex_3f.Thm_GlobalTheory_HeisOrbitSmooth_opR_apply
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_2c.hex_57.Thm_GlobalTheory_Mem_VolExists_mat_one
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_VolPairExists_mat_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
open GlobalTheory.HeisOrbit
noncomputable section
open GlobalTheory GlobalTheory.HeisOrbitSmooth
open scoped ContDiff
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
local notation "Vs" κ => (κ → mixedEmbedding.mixedSpace F) × (κ → mixedEmbedding.mixedSpace F)
namespace GlobalTheory.HeisOrbitSmooth
theorem _root_.solution (M : Model σ X W) (γ : Multiplicative ℝ →* UA σ W.J) : opR M γ 0 = 1 := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [opR_apply, opL_apply, ofAdd_zero, map_one, mat_one, Matrix.transpose_one, Matrix.mul_one, archCo_lift]
  rfl
end GlobalTheory.HeisOrbitSmooth
