-- Prove2me | solution 1 for LateralTheory.E.stupidPf.cpull_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:34:57.770488+00:00
-- url     : https://prove2.me/submissions/dbff4d16-e39f-44c1-a1ee-e962ce5dc784

import Definitions.hex_87.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_CxDescPf
import Definitions.hex_a5.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_stupidPf
import Theorems.hex_e7.hex_4c.Thm_LateralTheory_E_stupidPf_cpull_comp
import Theorems.hex_b3.hex_a5.Thm_LateralTheory_E_stupidPf_cpull_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex LateralTheory.E.CxDescPf
open LateralTheory LateralTheory.E LateralTheory.E.stupidPf
namespace LateralTheory.E.stupidPf
theorem _root_.solution {R : Type} [CommRing R] {K L : Cx R} (e : K ≅ L) (I : Cx R) (n : ℤ) :
    Function.Bijective (cpull e.hom I n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨cpull e.inv I n, fun x => ?_, fun x => ?_⟩
  · rw [← cpull_comp, e.inv_hom_id, cpull_id]
  · rw [← cpull_comp, e.hom_inv_id, cpull_id]
end LateralTheory.E.stupidPf
