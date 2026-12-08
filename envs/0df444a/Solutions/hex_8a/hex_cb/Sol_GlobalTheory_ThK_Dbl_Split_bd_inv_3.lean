-- Prove2me | solution 3 for GlobalTheory.ThK.Dbl.Split.bd_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:45:27.681485+00:00
-- url     : https://prove2.me/submissions/94886287-0681-4143-8e6c-b84c0a880db5

import Definitions.hex_78.hex_77.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnr
import Definitions.hex_56.hex_86.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrSplitA
import Definitions.hex_d7.hex_bb.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrSplitL
import Definitions.hex_5c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGL
import Definitions.hex_f5.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormUniformiserEqInvAbsNorm
import Definitions.hex_dc.hex_32.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrSplit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Split
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory.ThK PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locpair PositivityTheory.ThKH.Locrep
open GlobalTheory.Doubling (absE)
open GlobalTheory.SplitFlip (invT)
open Matrix (fromBlocks fromRows GeneralLinearGroup)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {Y : Spc F E n}
variable {k : Type} [Field k]
theorem solution (x y : GL (Fin n) k) : ((bd x y)⁻¹).1 = fromBlocks (x⁻¹).1 0 0 (y⁻¹).1 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold fromBlocks; first | rfl | omega | ring | norm_num | simp_all | grind)
