-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairBridge.c_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:23:59.349668+00:00
-- url     : https://prove2.me/submissions/52e8b4f2-a28b-48d6-8484-564178cfaf47

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_ec.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityGenericUnitaryStatement
import Definitions.hex_8c.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityTopCycleStatement
import Definitions.hex_a9.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActionUnipotentRadicalReal
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairBridge
open CompanionTheory.D.LK (Pos key)
open PositivityTheory.RgBcC.RealD (annL creL liftL xL bdL adLL adCL evLc evLv evKP kA pA inUU omU SuppL DegL IsPairA)
open GlobalTheory.CompanionTheory.PairMult (annq creq liftq Tl Ts bdq adLq lFq c1 c2 ev2 evB SuppQ DegQ inUL inKU omQ topq PairRel IsSubL)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.PairBridge
theorem _root_.solution (E1 E2 : Fin n → Fin n → Module.End ℂ V) (p q : Fin n) :
    c1 E1 E2 p q - c2 E1 E2 p q = lFq E1 E2 false p q := by
  unfold c1 c2
  rw [← smul_sub]
  have : lFq E1 E2 true p q + lFq E1 E2 false p q - (lFq E1 E2 true p q - lFq E1 E2 false p q) =
      (2 : ℂ) • lFq E1 E2 false p q := by
    rw [two_smul]
    abel
  rw [this, smul_smul]
  norm_num
end GlobalTheory.CompanionTheory.PairBridge
