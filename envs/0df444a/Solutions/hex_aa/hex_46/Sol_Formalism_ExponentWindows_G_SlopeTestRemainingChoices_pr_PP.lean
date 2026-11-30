-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.pr_PP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:37:07.277332+00:00
-- url     : https://prove2.me/submissions/cb1710b0-b733-4429-98f1-4ef592fc4931

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_4b.hex_dd.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_PPoly_map
import Theorems.hex_55.hex_ad.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_pr_polyAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {O : Type} [CommRing O] {B : E.Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : E.Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  {S : E.LevelData L c ell Λ r} {LL : Type} [Field LL] [Algebra O LL]
  {Ks : ℕ → Type} [∀ s, CommRing (Ks s)] [∀ s, Algebra LL (Ks s)] {Δ D : Type}
  [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (R : LevelModel S LL Ks Δ D) (u : Oˣ) (hu : R.HasU u) (s : ℕ) (hs : s < ell) (ℓ E : ℕ)
    (JS : Finset ℤ) (e : S.Lv) :
    R.pr s (Formalism.ExponentWindows.E.polyAct (PPoly u ℓ E JS) (S.gE s) e) =
      (R.lev s).pAct (PPoly (R.lev s).u ℓ E JS) (R.pr s e) := by
  have hu' : Units.map ((algebraMap O LL : O →+* LL) : O →* LL) u = (R.lev s).u :=
    Units.ext_iff.mpr (by rw [Units.coe_map]; exact (hu s hs).symm)
  rw [pr_polyAct R s hs, PPoly_map, hu']
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
