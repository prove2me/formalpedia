-- Prove2me | solution 1 for GlobalTheory.DifferentAtBasePlace.leastSplitAuxiliaryPrime_not_dvd_discr_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T21:46:43.185707+00:00
-- url     : https://prove2.me/submissions/c23d6561-2952-4887-819b-42084884b691

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassC0PrimeNotExceptional
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryPlaceNotDvdDifferentBaseField
import Theorems.hex_a6.hex_67.Thm_P2M_GlobalTheory_DifferentAtBasePlace_ne_of_mod_eq_one__cb1a92935588
import Theorems.hex_01.hex_f3.Thm_GlobalTheory_DifferentAtBasePlace_natAbs_discr_F_dvd
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_10.hex_b6.Thm_GlobalTheory_ChiGrid_leastSplitAuxiliaryPrimeThetaChain_spec
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.SqTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DifferentAtBasePlace
namespace GlobalTheory.DifferentAtBasePlace
theorem _root_.solution (D : D7) : ¬ q0 D ∣ (discr D.host.F).natAbs := by
  obtain ⟨hp, hm, -⟩ := leastSplitAuxiliaryPrimeThetaChain_spec D
  intro h
  have hc : q0 D ∣ Formalism.BasicNotions.LevelStarExponents.condE D :=
    D.host.der.discr_primes.1 _ hp (Int.natCast_dvd.2 (h.trans (natAbs_discr_F_dvd D)))
  exact ne_of_mod_eq_one' hm (dvd_mul_of_dvd_right hc _) hp.one_lt rfl
end GlobalTheory.DifferentAtBasePlace
