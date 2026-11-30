-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.PbSumPf.spc_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:50:16.980726+00:00
-- url     : https://prove2.me/submissions/954b4397-6e46-4896-8418-f1b1335a444c

import Definitions.hex_46.hex_fc.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsSumPfR
import Definitions.hex_9a.hex_64.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPbSumPfR
import Theorems.hex_f7.hex_fb.Thm_LateralTheory_CohomologicalPurity_TubeCut_PbSumPf_types_univ
import Theorems.hex_e3.hex_56.Thm_LateralTheory_CohomologicalPurity_TubeCut_PbSumPf_univ_of_eval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.PbSumPf
namespace LateralTheory.CohomologicalPurity.TubeCut.PbSumPf
theorem _root_.solution {A : Type} (F : Discrete A ⥤ Spc) (c : Cocone F) (hc : IsColimit c) : IsUniversalColimit c :=
  univ_of_eval (C := SimplexCategoryᵒᵖ) (D := PSh) F c fun n =>
    univ_of_eval (C := Scheme.{0}ᵒᵖ) (D := Type) _ _ fun Y =>
      types_univ _ (isColimitOfPreserves _ (isColimitOfPreserves ((evaluation _ _).obj n) hc))
end LateralTheory.CohomologicalPurity.TubeCut.PbSumPf
