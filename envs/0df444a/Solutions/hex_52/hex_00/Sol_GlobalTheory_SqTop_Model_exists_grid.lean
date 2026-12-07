-- Prove2me | solution 1 for GlobalTheory.SqTop.Model.exists_grid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:05:15.49904+00:00
-- url     : https://prove2.me/submissions/bdfcccdc-1ec2-40e7-9655-0ce3671633e0

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_df.hex_ea.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SetAtOfSizeAt
import Definitions.hex_8b.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyGridDataIff
import Definitions.hex_c8.hex_a1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AuxiliaryPrimeNeTypePrime
import Theorems.hex_5e.hex_dc.Thm_GlobalTheory_SqTop_Model_auxiliary_prime_ne_type_prime
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_23.hex_1f.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_size
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e0.hex_74.Thm_GlobalTheory_ChiGridModel_exists_levCh_gridData
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.IndefR Formalism.IndefR.Links IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.SqTop GlobalTheory.SqTop.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.SqTop.Model
theorem _root_.solution {large₂ : SizeData₂ D} (h : Rec large₂) (C : Formalism.L2.Host.CharFrame D) (h1 : D.host.pde % LevelStarExponents.condE D = 1)
    (h2 : D.host.pde' % LevelStarExponents.condE D = 1) (sc : GlobalTheory.ChiGrid.Consts) :
    ∃ Lc : LevCh D Unit, Lc.C = C ∧ Lc.Is () ∧ Nonempty (GridData Lc sc) := by
  obtain ⟨Pm, -⟩ := h.size.1
  exact GlobalTheory.ChiGridModel.exists_levCh_gridData C sc Pm.g_mod h1 h2 (auxiliary_prime_ne_type_prime h)
end GlobalTheory.SqTop.Model
