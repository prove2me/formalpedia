-- Prove2me | solution 1 for PositivityTheory.ThKF0.Chr.ax_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:02:46.769686+00:00
-- url     : https://prove2.me/submissions/ec86ff67-c720-45ef-a834-3ccc221e9c51

import Definitions.hex_e8.hex_da.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_ExistsDoubledUnitaryBlock
import Definitions.hex_d2.hex_99.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_DetConjMulVec
import Definitions.hex_fe.hex_4b.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_FrOfFrame
import Definitions.hex_6e.hex_84.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_AdelInt
import Definitions.hex_47.hex_ca.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LagLine
import Definitions.hex_70.hex_88.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_DoubledUnitaryCharacterTrivialOfSiegel
import Definitions.hex_19.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetGramOfHermitianSelfDualLatticeSpace
import Definitions.hex_5a.hex_54.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_LawWLevi
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_97.hex_d7.Thm_PositivityTheory_ThKF0_Chr_axB
import Theorems.hex_9b.hex_49.Thm_PositivityTheory_ThKF0_Chr_axDelta_of
import Theorems.hex_99.hex_d7.Thm_PositivityTheory_ThKF0_Chr_axImp_of
import Theorems.hex_12.hex_1a.Thm_PositivityTheory_ThKF0_lagLine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Chr
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
namespace PositivityTheory.ThKF0.Chr
theorem _root_.solution (hA : PositivityTheory.Mix.AdelSt) {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) : Ax (adeleClass F) ψ :=
  { axB hψ with delta := axDelta_of lagLine hψ, imp := axImp_of hA hψ }
end PositivityTheory.ThKF0.Chr
