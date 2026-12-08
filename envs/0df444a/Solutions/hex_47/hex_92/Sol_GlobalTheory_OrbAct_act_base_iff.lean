-- Prove2me | solution 1 for GlobalTheory.OrbAct.act_base_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:25:16.341613+00:00
-- url     : https://prove2.me/submissions/100e42b5-ce6f-4ce5-ab16-598244d01289

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_90.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalFramesSameGramOneUnitaryOrbitStatement
import Definitions.hex_49.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagUnitaryOrbitActionTransitiveWithStabilizer
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at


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

namespace GlobalTheory.OrbAct
theorem _root_.solution (hx : IsBase W x₀) (γ : (NFlagQ V d.e).prod (GQ W)) :
    act d hx γ (base hx) = base hx ↔ (rat x₀ : Mx D W.rank ρ) ⬝ blockX d γ.1.1.1 = mt W γ.1.2 ⬝ rat x₀ := by
  constructor
  · intro h
    have h' := act_spec d hx γ (base hx)
    rw [h] at h'
    exact h'
  · intro h
    exact orb_ext d γ.1.1.2 ((act_spec d hx γ (base hx)).trans h.symm)
end GlobalTheory.OrbAct
