-- Prove2me | solution 1 for LateralTheory.E.SepTensorPf.SepTensor_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:44:21.255941+00:00
-- url     : https://prove2.me/submissions/e0572112-3102-42fe-bef9-722c7c732317

import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Definitions.hex_d8.hex_aa.Def_Development_EtaleCohomology_EtaleSheaves_SepTensorPf
import Theorems.hex_ae.hex_f4.Thm_LateralTheory_E_SHTensorPf_intPush
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.SepTensorPf
namespace LateralTheory.E.SepTensorPf
theorem _root_.solution : LateralTheory.E.SHTensorPf.SepTensor := by
  intro A X B Z x b u v hp _ hX _ hb _ hZ
  obtain ⟨_, hXs⟩ := hX
  have hu : u.hom.IsIntegral := LateralTheory.E.SHTensorPf.intPush hp hb
  let f : X →+* IsLocalRing.ResidueField Z := (IsLocalRing.residue Z).comp u.hom
  have hf : f.IsIntegral := RingHom.IsIntegral.trans u.hom (IsLocalRing.residue Z) hu
    (RingHom.isIntegral_of_surjective _ IsLocalRing.residue_surjective)
  let _ : Algebra X (IsLocalRing.ResidueField Z) := f.toAlgebra
  have : Algebra.IsIntegral X (IsLocalRing.ResidueField Z) := ⟨hf⟩
  have : Algebra.IsIntegral (IsLocalRing.ResidueField X) (IsLocalRing.ResidueField Z) :=
    Algebra.IsIntegral.tower_top X
  exact Algebra.IsAlgebraic.isSepClosed (F := IsLocalRing.ResidueField X)
end LateralTheory.E.SepTensorPf
