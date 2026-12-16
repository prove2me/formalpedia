-- Prove2me | solution 1 for GlobalTheory.LevPrimeMid.mxAt_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:33:23.567584+00:00
-- url     : https://prove2.me/submissions/60b6e9bc-5575-4ace-be97-5c99f0c542c6

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_2b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DataAsCombinationsAtSplitPlacesProofStatement
import Definitions.hex_0a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumChangeAtSplitPlacesProofStatement
import Definitions.hex_c6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticePrescribedFinitelyManySplitPlacesStatement
import Definitions.hex_67.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionByZeroAtSplitPlacesProofStatement
import Definitions.hex_ec.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContractionOfVacuumCombinationsProofStatement
import Definitions.hex_ec.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiVacuumOperatorZeroOrLeftInvertibleStatement
import Definitions.hex_46.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleStepSmallPairsValueAllGluedSplitPlacesProoStatement
import Definitions.hex_15.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapPreservesVacuumProofStatement
import Definitions.hex_0b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleStepEqTwoThetaColumnLiftsStatement
import Definitions.hex_de.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselThetaContractionExtendByZeroVacuumSmoothStatement
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BilinearVacuumCentralCharacter
import Definitions.hex_fa.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamifiedOperatorsBijectiveAtPlacesStatement
import Definitions.hex_56.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLevelPrimeLawDoubleStep
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_8b.Thm_Formalism_NG_IdemLiftAlt_mul_mem_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel IsLocalRing GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevPrimeMid
variable {D : D7}
namespace GlobalTheory.LevPrimeMid
theorem _root_.solution (P : Pl D → Prop) {m n r : ℕ} {x : Mx D m n} (hx : MxAt P x) (M : Matrix (Fin n) (Fin r) (AE D)) :
    MxAt P (x * M) := fun i j => by
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hx i l)
end GlobalTheory.LevPrimeMid
