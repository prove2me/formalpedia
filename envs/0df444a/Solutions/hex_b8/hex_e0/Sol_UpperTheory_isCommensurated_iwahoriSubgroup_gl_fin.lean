-- Prove2me | solution 1 for UpperTheory.isCommensurated_iwahoriSubgroup_gl_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T03:32:58.566977+00:00
-- url     : https://prove2.me/submissions/93666508-fe8e-4c05-8e5d-17620b3e6aa7

import Mathlib
import Definitions.hex_3a.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_AuxiliaryPrimeFunction
import Definitions.hex_ed.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriDoubleCosetTorusNilpotent
import Definitions.hex_c6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddCharConductorMaxIdeal
import Definitions.hex_ac.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeedOrbKVanish
import Definitions.hex_f3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IwahoriSubgroupDefinitionsAgree
import Definitions.hex_c0.hex_ef.Def_Development_AutomorphicArithmetic_IwahoriCommensurability_IsCommensuratedIwahoriGl
import Definitions.hex_97.hex_d8.Def_Development_AutomorphicArithmetic_IwahoriCommensurability_IsCommensuratedIwahoriSubgroupGlFin
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_54.hex_30.Thm_GlobalTheory_IwEq_iwahori_eq_glnLocal_iwahori
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_75.hex_b4.Thm_UpperTheory_isCommensurated_iwahori_gl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG
namespace UpperTheory
theorem _root_.solution :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ), Formalism.UG.IsCommensurated (GlobalTheory.SmGL.iwahori k (Fin n)) := by
  intro k _ _ _ _ n
  rw [GlobalTheory.IwEq.iwahori_eq_glnLocal_iwahori k n]
  exact UpperTheory.isCommensurated_iwahori_gl k n
end UpperTheory
