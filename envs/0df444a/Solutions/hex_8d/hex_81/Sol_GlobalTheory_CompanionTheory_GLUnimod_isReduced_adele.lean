-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GLUnimod.isReduced_adele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:20:59.100383+00:00
-- url     : https://prove2.me/submissions/ebfc09d0-c8e8-46f2-9799-b87c7cb51e33

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_76.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRadNMulLevM
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_45.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModularCharacterAdelicGLEqOne
import Theorems.hex_da.hex_d7.Thm_Formalism_BranchingDeterminantCap_BsForm_eq_zero
import Theorems.hex_77.hex_d4.Thm_Formalism_L2_Col_IsFrameMod_eq_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b8.hex_e4.Thm_GlobalTheory_EisCont_Dominated_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open MeasureTheory Filter NumberField IsDedekindDomain
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicPointsUnimod
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GLUnimod
namespace GlobalTheory.CompanionTheory.GLUnimod
theorem _root_.solution (F : Type) [Field F] [NumberField F] : IsReduced (AF F) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hx
  have h1 : x.1 = 0 := by
    have : (x.1) ^ m = 0 := congrArg Prod.fst hm
    have hr : IsReduced (Ainf F) := inferInstanceAs (IsReduced (∀ v : InfinitePlace F, v.Completion))
    exact IsReduced.eq_zero _ ⟨m, this⟩
  have h2 : x.2 = 0 := by
    refine FiniteAdeleRing.ext _ fun v => ?_
    have : (x.2 ^ m) v = 0 := congrArg (fun y : AF F => y.2 v) hm
    exact IsReduced.eq_zero _ ⟨m, this⟩
  exact Prod.ext h1 h2
end GlobalTheory.CompanionTheory.GLUnimod
