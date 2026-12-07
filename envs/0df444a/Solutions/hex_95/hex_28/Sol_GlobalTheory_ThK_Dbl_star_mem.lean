-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.star_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:15:29.597649+00:00
-- url     : https://prove2.me/submissions/874e571b-3bb2-42a9-83bf-e846beae3864

import Definitions.hex_d9.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SliceSeminorm
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_3e.hex_96.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsEqAdelicCharMul
import Definitions.hex_6b.hex_54.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumStarAndSchAStar
import Definitions.hex_5c.hex_60.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThetaBox
import Theorems.hex_bc.hex_6c.Thm_GlobalTheory_CompanionTheory_ThetaReal_thetaSum_star_and_schA_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GroundTheory.Automorphic.GJMatrix GroundTheory.Global
attribute [local instance 100000] measurableSpace_adeleRing
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
  {Φ : (κ ⊕ κ → AF F) → ℂ}
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution {φ : (κ → AF F) → ℂ} (h : φ ∈ schA F κ) : star φ ∈ schA F κ :=
  (GlobalTheory.CompanionTheory.ThetaReal.thetaSum_star_and_schA_star F κ φ).2 h
end GlobalTheory.ThK.Dbl
