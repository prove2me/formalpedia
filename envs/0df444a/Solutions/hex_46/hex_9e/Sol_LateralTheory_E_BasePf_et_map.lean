-- Prove2me | solution 1 for LateralTheory.E.BasePf.et_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:54:45.742159+00:00
-- url     : https://prove2.me/submissions/4f925fdc-d8ff-475e-893f-9219fd07eb7d

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_bc.hex_f8.Def_Development_EtaleCohomology_EtaleSheaves_BasePf
import Theorems.hex_f0.hex_aa.Thm_LateralTheory_E_BasePf_polyPO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.BasePf
namespace LateralTheory.E.BasePf
theorem _root_.solution {A C : CommRingCat.{0}} (f : A ⟶ C) (hf : Et f) :
    Et (CommRingCat.ofHom (Polynomial.mapRingHom f.hom)) := by
  have : (RingHom.toMorphismProperty RingHom.Etale).IsStableUnderCobaseChange :=
    RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr RingHom.Etale.isStableUnderBaseChange
  exact (RingHom.toMorphismProperty RingHom.Etale).of_isPushout (polyPO f) hf
end LateralTheory.E.BasePf
