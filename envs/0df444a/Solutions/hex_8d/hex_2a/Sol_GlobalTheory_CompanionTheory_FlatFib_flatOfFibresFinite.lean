-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FlatFib.flatOfFibresFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:00:42.609544+00:00
-- url     : https://prove2.me/submissions/f2447e15-08c6-4109-8115-4b0b32c2df1e

import Mathlib
import Definitions.hex_e9.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZarhinDualPolarisation_FlatFiniteFibres_FlatOfFibresFinite
import Definitions.hex_29.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FlatOfIsFiniteOfFinitePresentationOfFlatGeometri
import Definitions.hex_72.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfFibresFinite
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ad.hex_07.Thm_GlobalTheory_flat_of_isFinite_of_finitePresentation_of_flat_geometric_fibres
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlatFib
namespace GlobalTheory.CompanionTheory.FlatFib
theorem _root_.solution : PositivityTheory.Tls2.Zar3.Ch1.FlatOfFibresFinite := by
  intro R _ X Y f h1 h0 h2 h3 H
  exact GlobalTheory.flat_of_isFinite_of_finitePresentation_of_flat_geometric_fibres _ X Y f h1 h0 h2 h3 H
end GlobalTheory.CompanionTheory.FlatFib
