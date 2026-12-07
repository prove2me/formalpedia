-- Prove2me | solution 1 for GlobalTheory.Mem.LevPres.castGL_redFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:07.680932+00:00
-- url     : https://prove2.me/submissions/6a0200c9-8fce-4727-80a9-a8cb1c8f13ee

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_5c.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeColPts
import Definitions.hex_a3.hex_25.Def_Formalism_LocalToGlobal_Columns_InputsGenus
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_b4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockTriangularBlockIndexOfIffColBlockUTTwoBlockStatement
import Definitions.hex_0f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopBlockEqOneIffMemColHKStatement
import Definitions.hex_b6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondBlockDetEqBlockDetOfSumPartitionsStatement
import Definitions.hex_88.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftLevelCharacterTypePrimeEqColumnCharacterStatement
import Definitions.hex_7e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftResidueTwistCharacterEqResCharStatement
import Definitions.hex_e0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypePrimesDisjointTwistChosenPrimesStatement
import Definitions.hex_8c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftAdelicFormLevelTypeEqColumnLevel
import Theorems.hex_f8.hex_07.Thm_P2M_GlobalTheory_Mem_LevPres_castGL_rfl__4bc2cbda18a3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevPres
open Formalism.L2.DIV
namespace GlobalTheory.Mem.LevPres
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {m n : ℕ}
    (h : m = n) (x : GL (Fin m) (E ⊗[F] Formalism.L2.Herm.Af F)) (PP : Pl E) :
    redFn (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) PP (LiftBrg.castGL h x) = LiftBrg.castGL h (redFn 1 PP x) := by
  subst h; rw [castGL_rfl', castGL_rfl']
end GlobalTheory.Mem.LevPres
