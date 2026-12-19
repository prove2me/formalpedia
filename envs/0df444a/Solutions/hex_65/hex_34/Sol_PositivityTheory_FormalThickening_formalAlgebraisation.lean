-- Prove2me | solution 1 for PositivityTheory.FormalThickening.formalAlgebraisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T01:30:05.487477+00:00
-- url     : https://prove2.me/submissions/385761b2-1ea5-4b82-be15-9a74364c7f9d

import Mathlib
import Definitions.hex_0b.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FormalAlgebraisation_GEClosedProj
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_c5.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalMorphismUniquenessStatement
import Definitions.hex_58.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsoOfThickeningsStatement
import Definitions.hex_12.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalMorphismExistenceStatement
import Definitions.hex_73.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GrothendieckExistenceClosedProjStatement
import Definitions.hex_df.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalAlgebraisationSchemesStatement
import Definitions.hex_d0.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GrothendieckExistenceClosedStatement
import Definitions.hex_28.hex_74.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FormalAlgebraisation_Development
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_75.hex_2a.Thm_GlobalTheory_T_formal_algebraisation_schemes
import Theorems.hex_74.hex_70.Thm_GlobalTheory_T_formal_morphism_existence
import Theorems.hex_8b.hex_e3.Thm_GlobalTheory_T_formal_morphism_uniqueness
import Theorems.hex_d6.hex_cd.Thm_GlobalTheory_T_grothendieck_existence_closed
import Theorems.hex_49.hex_26.Thm_GlobalTheory_T_grothendieck_existence_closed_proj
import Theorems.hex_91.hex_ab.Thm_GlobalTheory_T_iso_of_thickenings
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
open PositivityTheory PositivityTheory.FormalThickening
namespace PositivityTheory.FormalThickening
theorem _root_.solution : GlobalTheory.Published.FormalAlgebraisation := by
  refine ⟨?_, GlobalTheory.T.formal_algebraisation_schemes GlobalTheory.T.grothendieck_existence_closed_proj⟩
  intro R _ _ I hI X Z hX hZs hZl hZq Y β b hb hβ f hf hfβ
  obtain ⟨g, hg⟩ := GlobalTheory.T.formal_morphism_existence GlobalTheory.T.grothendieck_existence_closed GlobalTheory.T.iso_of_thickenings R I hI X Z hX hZs hZl hZq Y β b hb hβ f hf hfβ
  refine ⟨g, hg, fun g' hg' => ?_⟩
  exact GlobalTheory.T.formal_morphism_uniqueness R I hI X Z hX hZs Y b hb g' g (fun e => (hg' e).trans (hg e).symm)
end PositivityTheory.FormalThickening
