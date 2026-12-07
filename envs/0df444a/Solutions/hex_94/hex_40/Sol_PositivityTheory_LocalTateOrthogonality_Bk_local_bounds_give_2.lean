-- Prove2me | solution 2 for PositivityTheory.LocalTateOrthogonality.Bk.local_bounds_give
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:10:06.723648+00:00
-- url     : https://prove2.me/submissions/75e75f73-2f9d-4b99-9a61-84fd8112cac3

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_94.hex_49.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_FontaineBoundsAllRecordsStatement
import Definitions.hex_c1.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_TateFilQuotAllRecordsStatement
import Definitions.hex_c7.hex_20.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_Adm8AllRecordsStatement
import Definitions.hex_c4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_FundamentalSequenceContinuityAllStatement
import Definitions.hex_36.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoDimensionRightExactStatement
import Definitions.hex_e0.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoCokernelOfDualityEulerStatement
import Definitions.hex_d9.hex_01.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_ExistsCochain
import Definitions.hex_1f.hex_d9.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_LocalBoundOfAllInputs
import Theorems.hex_69.hex_4e.Thm_GlobalTheory_T_blochKato_cokernel_of_duality_euler
import Theorems.hex_e8.hex_23.Thm_GlobalTheory_T_blochKato_dimension_rightExact
import Theorems.hex_f7.hex_2c.Thm_GlobalTheory_T_localSituation_adm5_of_D7
import Theorems.hex_d5.hex_15.Thm_GlobalTheory_T_localSituation_adm6_of_D7
import Theorems.hex_4e.hex_e5.Thm_GlobalTheory_T_localSituation_adm7_of_D7
import Theorems.hex_a3.hex_4b.Thm_GlobalTheory_T_localSituation_adm8_forall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.CompanionTheory.LocDual
noncomputable section
open PositivityTheory PositivityTheory.LocalTateOrthogonality PositivityTheory.LocalTateOrthogonality.Bk
namespace PositivityTheory.LocalTateOrthogonality.Bk
theorem _root_.solution (hT : Formalism.GaloisCohomology.LocalTateDualityK) (hE : Formalism.GaloisCohomology.LocalEulerCharK)
    (hA : ∀ D : D7, LocalSituation.adm5 D → LocalSituation.adm6 D → LocalSituation.adm7 D → LocalSituation.adm8 D → ∀ (l : ℕ) [Fact l.Prime]
      (K : FinExt l), LocalSituation.bkADim ((D.loc l).PD K) → bkACore ((D.loc l).PD K))
    (hB : ∀ (D : D7) (l : ℕ) [Fact l.Prime] (K : FinExt l), bkACore ((D.loc l).PD K) →
      bkBCore ((D.loc l).PD K)) (D : D7) : LocalSituation.Conclusion5 D := by
  intro l _ K
  have h5 := GlobalTheory.T.localSituation_adm5_of_D7 D
  have h6 := GlobalTheory.T.localSituation_adm6_of_D7 D
  have h7 := GlobalTheory.T.localSituation_adm7_of_D7 D
  have h8 := GlobalTheory.T.localSituation_adm8_forall D
  have hd := GlobalTheory.T.blochKato_dimension_rightExact D h5 h6 h7 l K
  have ha := hA D h5 h6 h7 h8 l K hd.1
  have hb := hB D l K ha
  have hc := GlobalTheory.T.blochKato_cokernel_of_duality_euler hT hE D l K ha hb
  exact ⟨ha, hd.1, hd.2, hb, hc⟩
end PositivityTheory.LocalTateOrthogonality.Bk
