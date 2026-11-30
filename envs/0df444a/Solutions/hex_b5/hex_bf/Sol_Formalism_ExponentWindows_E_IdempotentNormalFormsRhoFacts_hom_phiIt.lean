-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.hom_phiIt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:41:49.464762+00:00
-- url     : https://prove2.me/submissions/8b09c794-d124-4fd9-900d-8d9146f68cfb

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.ExponentWindows.E
open PowerSeries
namespace IdempotentNormalFormsRhoFacts
section basic
variable {O : Type} [CommRing O] {V : Type} [AddCommGroup V] [Module (PowerSeries O) V]
end basic
section lat
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
private theorem phiIt_succ_lemma (i : ZMod n) (k : ℕ) (v : V) :
    L.phiIt i (k + 1) v = L.φ (i + ((k + 1 : ℕ) : ZMod n)) (L.phiIt i k v) := rfl
variable {L}
end lat
section hom
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V V' : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] [AddCommGroup V'] [Module (PowerSeries O) V']
  {L : Lat B n V} {L' : Lat B n V'} (h : LatHom L L')
end hom
end IdempotentNormalFormsRhoFacts
open IdempotentNormalFormsRhoFacts
namespace IdempotentNormalFormsRhoFacts
end IdempotentNormalFormsRhoFacts
end Formalism.ExponentWindows.E
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V V' : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] [AddCommGroup V'] [Module (PowerSeries O) V']
  {L : Lat B n V} {L' : Lat B n V'} (h : LatHom L L')
namespace Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
theorem _root_.solution (i : ZMod n) (k : ℕ) (v : V) : h.f (L.phiIt i k v) = L'.phiIt i k (h.f v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [phiIt_succ_lemma, phiIt_succ_lemma, h.φ_comm, ih]
end Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
