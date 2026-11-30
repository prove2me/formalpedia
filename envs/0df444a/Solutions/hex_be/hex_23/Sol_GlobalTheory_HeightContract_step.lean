-- Prove2me | solution 1 for GlobalTheory.HeightContract.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:56:51.200327+00:00
-- url     : https://prove2.me/submissions/5692c4b3-a0d7-4ba2-bd15-3118bed18dd8

import Mathlib
import Definitions.hex_c6.hex_e7.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_AlgStep
import Definitions.hex_ec.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeHeightComapFiniteType
import Theorems.hex_4f.hex_9c.Thm_P2M_ReciprocityTheory_CA_height_le_height_comap_of_eval__surjective_53198ccc5ac1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightContract
namespace GlobalTheory.HeightContract
theorem _root_.solution (R S : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [CommRing S] [IsDomain S]
    (f : R →+* S) (hf : Function.Injective f) (x : S) (hgen : Function.Surjective (Polynomial.eval₂RingHom f x))
    (halg : ∃ g : Polynomial R, g ≠ 0 ∧ Polynomial.eval₂ f x g = 0) (q : Ideal S) [q.IsPrime] :
    q.height ≤ (q.comap f).height :=
  ReciprocityTheory.CA.height_le_height_comap_of_eval₂_surjective f hf x hgen halg q
end GlobalTheory.HeightContract
