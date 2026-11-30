-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.freeGm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:48:56.071667+00:00
-- url     : https://prove2.me/submissions/99d328cd-63e3-4ddf-8baa-a20d609e2246

import Definitions.hex_e3.hex_99.Def_Formalism_WachLatticeTwists_HodgeTateChains_H2KilledByTateDuality
import Definitions.hex_0f.hex_45.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_TwistKill
import Definitions.hex_ee.hex_ac.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_H2KilledByTateDuality
import Theorems.hex_fb.hex_0b.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_freeMono
import Theorems.hex_20.hex_95.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_freePiece
import Theorems.hex_fb.hex_5a.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_freeExt
import Theorems.hex_81.hex_bc.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_halving
import Theorems.hex_3b.hex_e1.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_piece


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatFreeGm := by
  intro ℓ _ w m hm h2 hw U a D hD hP hlog hLL i j hij
  refine halving (fun x => rI ℓ m U (a + x) + m + 2) (fun x => 2 + max 1 (rI ℓ m U (a + x)))
    (fun i j al => FreeIn ℓ (D.cup i j) al) (fun i j al al' h hF => freeMono _ al al' h hF)
    (fun i => freePiece ℓ w m hm h2 hw U (a + i) _ (D.piece i) _ (D.cup i (i + 1)) (hP i) (hlog i))
    (fun i k j al' al'' hik hkj hF'' hF' => ?_) i j hij
  obtain ⟨e0, e1, c1, c2, t5⟩ := hD i k j hik hkj
  have h := freeExt ℓ (D.H0 k j) (D.H0 i j) (D.H0 i k) (D.H1 k j) (D.H1 i j) (D.H1 i k)
    (D.i0 i k j) (D.p0 i k j) (D.dl i k j) (D.i1 i k j) (D.p1 i k j) (D.cup k j) (D.cup i j) (D.cup i k)
    _ _ al' al'' e0 e1 c1 c2 t5 (hLL k j hkj) (hLL i k hik) hF' hF''
  have hs := Finset.sum_Ico_consecutive (fun x => 2 + max 1 (rI ℓ m U (a + x))) hik.le hkj.le
  refine freeMono _ _ _ (le_of_eq ?_) h
  rw [← hs]; ring
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
