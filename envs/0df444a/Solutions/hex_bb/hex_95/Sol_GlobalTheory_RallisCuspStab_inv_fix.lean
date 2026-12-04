-- Prove2me | solution 1 for GlobalTheory.RallisCuspStab.inv_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:46:47.749847+00:00
-- url     : https://prove2.me/submissions/077af9da-f285-4969-a223-6682e83b9360

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_99.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActEquivSymmApply
import Definitions.hex_0d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalUnitaryLagrangianActionEqOfMemFrameUnipo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
open GlobalTheory GlobalTheory.RallisCuspStab
open GlobalTheory.MixModel GlobalTheory.RallisCusp
variable {D : D7}
namespace GlobalTheory.RallisCuspStab
theorem _root_.solution {n s : ℕ} (A B : Matrix (Fin n) (Fin n) (AE D)) (M : Matrix (Fin n) (Fin s) (AE D))
    (hBA : B * A = 1) (h : A ⬝ M = M) : B ⬝ M = M := by
  calc B ⬝ M = B ⬝ (A ⬝ M) := by rw [h]
    _ = M := by rw [← Matrix.mul_assoc, hBA, Matrix.one_mul]
end GlobalTheory.RallisCuspStab
