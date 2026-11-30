-- Prove2me | solution 1 for LateralTheory.KummerTheory.SHenCut.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:29:52.038434+00:00
-- url     : https://prove2.me/submissions/72d0e73d-9d7b-4d2e-9f35-410e09308b51

import Definitions.hex_03.hex_8c.Def_Development_EtaleCohomology_KummerTheory_SHenCut
import Definitions.hex_26.hex_ce.Def_Development_EtaleCohomology_KummerTheory_SHenCutPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.SHenCut
namespace LateralTheory.KummerTheory.SHenCut
theorem _root_.solution {J : Type} [SmallCategory J] [IsFiltered J] (D : J ⥤ CommRingCat.{0}) (c : Cocone D) (hc : IsColimit c)
    (f : Polynomial c.pt) : ∃ j, f ∈ lifts (show D.obj j →+* c.pt from (c.ι.app j).hom) := by
  classical
  choose j y hy using fun n => Concrete.isColimit_exists_rep D hc (f.coeff n)
  obtain ⟨S, hS⟩ := IsFiltered.sup_objs_exists (f.support.image j)
  refine ⟨S, (lifts_iff_coeff_lifts _).2 fun n => ?_⟩
  by_cases hn : n ∈ f.support
  · obtain ⟨g⟩ := hS (Finset.mem_image_of_mem j hn)
    exact ⟨(D.map g).hom (y n), (congrArg (fun t => t.hom (y n)) (c.w g)).trans (hy n)⟩
  · exact ⟨0, (map_zero _).trans (notMem_support_iff.1 hn).symm⟩
end LateralTheory.KummerTheory.SHenCut
