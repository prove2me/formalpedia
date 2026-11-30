-- Prove2me | solution 1 for GlobalTheory.T.pullbackCone_surjective_nilpotent_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:12:01.172606+00:00
-- url     : https://prove2.me/submissions/f5a32924-eba7-4c27-abef-7fa8b3f5b288

import Mathlib
import Definitions.hex_58.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackConeFstSndRingNilpotent
import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_f3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageUpOpen
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackConeFstSndRingNilpotentStatement
import Theorems.hex_72.hex_5b.Thm_GlobalTheory_pullbackCone_fst_snd_ring_nilpotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A B C : CommRingCat.{0}} (f : A ⟶ C) (g : B ⟶ C), Function.Surjective f.hom → IsNilpotent (RingHom.ker f.hom) → Function.Surjective g.hom → IsNilpotent (RingHom.ker g.hom) → (Function.Surjective (CommRingCat.pullbackCone f g).fst.hom ∧ IsNilpotent (RingHom.ker (CommRingCat.pullbackCone f g).fst.hom)) ∧ (Function.Surjective (CommRingCat.pullbackCone f g).snd.hom ∧ IsNilpotent (RingHom.ker (CommRingCat.pullbackCone f g).snd.hom)) ∧ (Function.Surjective ((CommRingCat.pullbackCone f g).fst ≫ f).hom ∧ IsNilpotent (RingHom.ker ((CommRingCat.pullbackCone f g).fst ≫ f).hom)) := by
  first | exact @GlobalTheory.pullbackCone_fst_snd_ring_nilpotent | exact GlobalTheory.pullbackCone_fst_snd_ring_nilpotent | (intros; apply GlobalTheory.pullbackCone_fst_snd_ring_nilpotent <;> assumption)
end _root_.GlobalTheory.T
