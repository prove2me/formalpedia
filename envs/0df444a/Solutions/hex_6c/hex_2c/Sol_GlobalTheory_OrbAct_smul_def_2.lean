-- Prove2me | solution 2 for GlobalTheory.OrbAct.smul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:51:42.891682+00:00
-- url     : https://prove2.me/submissions/ea847cf9-e09a-4eb0-97c7-e4f31df99231

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_90.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalFramesSameGramOneUnitaryOrbitStatement
import Definitions.hex_49.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagUnitaryOrbitActionTransitiveWithStabilizer
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.OrbAct
variable {D : D7}
variable {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
variable {W : HSp D} {x₀ : Matrix (Fin W.rank) (Fin ρ) D.host.E}
theorem solution (hx : IsBase W x₀) (γ : (NFlagQ V d.e).prod (GQ W)) (x : Orb W x₀) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (mulAct d hx).toSMul) γ x = act d hx γ x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold HSMul.hSMul; try unfold instHSMul; try unfold mulAct; first | rfl | simp_all | ring | omega | grind | aesop)
