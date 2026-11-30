-- Prove2me | solution 1 for LateralTheory.E.ChernCocycleFaceFormulas.etale_kummer_chern_cochain_coboundary_vanishes_on_triangles_of_local_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:09:31.197132+00:00
-- url     : https://prove2.me/submissions/914fc37d-62b7-4f3f-b947-883b865868cc

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_31.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleSecond
import Theorems.hex_5d.hex_0c.Thm_LateralTheory_E_ChernCocycleFaceFormulas_etale_kummer_chern_cochain_coboundary_triangle_eq_zero_of_qth_roots
import Theorems.hex_cf.hex_9b.Thm_LateralTheory_E_ChernClassRootLocalization_ev_res
import Theorems.hex_1a.hex_71.Thm_LateralTheory_E_ChernClassRootLocalization_sec_sep
import Theorems.hex_83.hex_80.Thm_LateralTheory_EtaleFoundations_FirstChernUniqueness_loc_and
import Theorems.hex_76.hex_88.Thm_LateralTheory_EtaleFoundations_FirstChernUniqueness_loc_imp
import Theorems.hex_e7.hex_0c.Thm_LateralTheory_EtaleFoundations_FirstChernUniqueness_root_line
import Theorems.hex_20.hex_4b.Thm_LateralTheory_EtaleFoundations_FirstChernUniqueness_sub_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleFaceFormulas
open LateralTheory.E.ChernClassRootLocalization
namespace LateralTheory.E.ChernCocycleFaceFormulas
theorem _root_.solution (hr : LateralTheory.E.ChernClassRootLocalization.LeafRootLoc) : LateralTheory.E.ChernClassExistence.EtaleKummerChernCochainCoboundaryVanishesOnTriangles := by
  intro q _ E L hi α hα U x
  apply sec_sep
  refine LateralTheory.EtaleFoundations.FirstChernUniqueness.loc_imp (LateralTheory.EtaleFoundations.FirstChernUniqueness.loc_and
    (LateralTheory.EtaleFoundations.FirstChernUniqueness.root_line hr q L hi U (x.sub 0 1 (by omega)))
    (LateralTheory.EtaleFoundations.FirstChernUniqueness.root_line hr q L hi U (x.sub 1 1 (by omega)))) fun V g hvw => ?_
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ := hvw
  rw [← LateralTheory.EtaleFoundations.FirstChernUniqueness.sub_res] at hv hw
  rw [← ev_res]
  exact (etale_kummer_chern_cochain_coboundary_triangle_eq_zero_of_qth_roots q L α hα V _ v w hv hw).trans (map_zero ((_ : Sec _ U →ₗ[_] Sec _ V))).symm
end LateralTheory.E.ChernCocycleFaceFormulas
