-- Prove2me | solution 1 for GlobalTheory.LocalIndEtAIC.lift_atComap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:26:03.835996+00:00
-- url     : https://prove2.me/submissions/381efb35-609d-4415-a67a-587919e727c1

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_13.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FlatMapMaximalIdealIsSeparable
import Definitions.hex_4a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDomainMonicRootsOfIsIndEtaleLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
open GlobalTheory GlobalTheory.LocalIndEtAIC
open Polynomial IsLocalRing
namespace GlobalTheory.LocalIndEtAIC
theorem _root_.solution {W O : Type} [CommRing W] [CommRing O] [IsLocalRing O] (v : W →+* O) :
    ∃ φ : Localization.AtPrime ((maximalIdeal O).comap v) →+* O,
      ∀ w, φ (algebraMap W _ w) = v w := by
  have hu : ∀ y : ((maximalIdeal O).comap v).primeCompl, IsUnit (v y) := fun y => by
    by_contra hy
    exact y.2 hy
  exact ⟨IsLocalization.lift hu, fun w => IsLocalization.lift_eq hu w⟩
end GlobalTheory.LocalIndEtAIC
