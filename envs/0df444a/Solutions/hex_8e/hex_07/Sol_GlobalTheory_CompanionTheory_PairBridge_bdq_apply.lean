-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairBridge.bdq_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:19:01.888657+00:00
-- url     : https://prove2.me/submissions/7db4457f-944c-40aa-85fd-9e85adde3d2e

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
theorem _root_.solution (E1 E2 : Fin n → Fin n → Module.End ℂ V) (y : Finset (Lr n) → V) :
    bdq E1 E2 y = (∑ l : Lr n, liftq n (Tl E1 E2 l) (annq l y)) +
      ∑ s : Bool, ∑ t : Bool, ∑ i : Pos n, ∑ j : Pos n, ∑ k : Pos n,
        if i.1.2 = j.1.1 ∧ k.1.1 = i.1.1 ∧ k.1.2 = j.1.2 then creq ((s == t), k) (annq (t, j) (annq (s, i) y)) else 0 := by
  unfold bdq
  rw [LinearMap.add_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [LinearMap.sum_apply]
    rfl
  · rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rfl
    · rfl
end GlobalTheory.CompanionTheory.PairBridge
