-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.G.pBOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T01:43:01.553436+00:00
-- url     : https://prove2.me/submissions/8a6e79ef-c3fa-423b-b81f-cf4d51740045

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Definitions.hex_ce.hex_1e.Def_Development_AutomorphicArithmetic_WhittakerHecke_QuasiIsoChainsOfCechConditionOfLocallySurjective
import Definitions.hex_80.hex_bc.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataExistsUniqueSimplexOfVertices
import Definitions.hex_14.hex_74.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataCechExistsUniqueSimplexOfVertices
import Definitions.hex_b9.hex_54.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataIsLocallySurjectiveEtale
import Definitions.hex_a4.hex_40.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataBundleIsLocallySurjectiveEtale
import Definitions.hex_5d.hex_89.Def_Development_AutomorphicArithmetic_WhittakerHecke_FirstChernClassProjBundleLineOfTwistEquiv
import Definitions.hex_bc.hex_9d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_PBOf
import Theorems.hex_b7.hex_0b.Thm_P2M_UpperTheory_Gal_KunnethLefschetz_G_PBData__map_aug_20a1c61a1ddb
import Theorems.hex_1e.hex_6b.Thm_UpperTheory_Gal_KunnethLefschetz_G_PBData_bunF_fst
import Theorems.hex_25.hex_08.Thm_UpperTheory_Gal_KunnethLefschetz_G_PBData_lineUnit_bunF
import Theorems.hex_2d.hex_89.Thm_UpperTheory_firstChernClass_projBundle_line_of_twist_equiv
import Theorems.hex_15.hex_e5.Thm_UpperTheory_projBundleData_bundle_isLocallySurjective_etale
import Theorems.hex_d5.hex_b5.Thm_UpperTheory_projBundleData_cech_existsUnique_simplex_of_vertices
import Theorems.hex_08.hex_9a.Thm_UpperTheory_projBundleData_existsUnique_simplex_of_vertices
import Theorems.hex_5c.hex_ba.Thm_UpperTheory_projBundleData_isLocallySurjective_etale
import Theorems.hex_1a.hex_fb.Thm_UpperTheory_quasiIso_chains_of_cech_condition_of_locallySurjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
namespace UpperTheory.Gal.KunnethLefschetz.G
theorem _root_.solution : UpperTheory.Gal.KunnethLefschetz.G.PBOf := by
  intro hIn q _ T W r d P hq L ε hL x hx
  haveI := P.smc
  haveI := P.suc
  haveI := P.sme
  haveI := P.sue
  have hS := UpperTheory.quasiIso_chains_of_cech_condition_of_locallySurjective (ZMod q) P.S P.Q P.pS (UpperTheory.projBundleData_existsUnique_simplex_of_vertices P) (UpperTheory.projBundleData_isLocallySurjective_etale P)
  have hE := UpperTheory.quasiIso_chains_of_cech_condition_of_locallySurjective (ZMod q) (cech P.e) P.Q (P.bunF ≫ P.pS) (UpperTheory.projBundleData_cech_existsUnique_simplex_of_vertices P) (UpperTheory.projBundleData_bundle_isLocallySurjective_etale P)
  rw [Functor.map_comp] at hE
  have hF : QuasiIso ((chains (ZMod q)).map P.bunF) := (quasiIso_iff_comp_right _ ((chains (ZMod q)).map P.pS)).1 hE
  refine UpperTheory.firstChernClass_projBundle_line_of_twist_equiv hIn q r d (cechAug P.c) (cechAug P.e) P.bunV P.bunF (fun i => hIn.a2 _ P.c _) (fun i => hIn.a2 _ P.e _)
    (fun i n => hIn.a1 _ ((chains (ZMod q)).map P.bunF) _ n) ?_ hq L ε ?_ x hx
  · rw [← Category.assoc, P.bunF_fst, P.ρmap_aug]
  · intro U y
    obtain ⟨s, h, e⟩ := pts_spec P.e y
    have h2 : ∀ t : Fin 2, pts P.e y t ≫ P.e = s := h
    rw [e, P.lineUnit_bunF s _ h2]
    exact hL U s _ h2
end UpperTheory.Gal.KunnethLefschetz.G
