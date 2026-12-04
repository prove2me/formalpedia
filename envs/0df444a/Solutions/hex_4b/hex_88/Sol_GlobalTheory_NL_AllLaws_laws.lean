-- Prove2me | solution 1 for GlobalTheory.NL.AllLaws.laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:29:52.046421+00:00
-- url     : https://prove2.me/submissions/83b5eaea-b808-4611-a799-d660f5a5b94d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionLawsOfRootsOfUnityStatement
import Definitions.hex_5e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachEtaleMapFrobeniusGaloisEquivariantStatement
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorThreeLayerPropertiesEveryPlace
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_36.hex_03.Thm_GlobalTheory_T_wachLevelExpansionLaws_of_rootsOfUnity
import Theorems.hex_25.hex_5a.Thm_GlobalTheory_T_wach_etale_map_frobenius_galois_equivariant
import Theorems.hex_eb.hex_41.Thm_GlobalTheory_TrivCrys_isCrys_lat_of_trivial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.AllLaws
namespace GlobalTheory.NL.AllLaws
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; Laws (HW l) (F l) h := by
  intro D HW F l _ K s LL h W E
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  exact ⟨GlobalTheory.T.wachLevelExpansionLaws_of_rootsOfUnity D HW l K s LL h, GlobalTheory.T.wach_etale_map_frobenius_galois_equivariant D HW F l K s LL h,
    GlobalTheory.TrivCrys.isCrys_lat_of_trivial W.one W.one_triv⟩
end GlobalTheory.NL.AllLaws
