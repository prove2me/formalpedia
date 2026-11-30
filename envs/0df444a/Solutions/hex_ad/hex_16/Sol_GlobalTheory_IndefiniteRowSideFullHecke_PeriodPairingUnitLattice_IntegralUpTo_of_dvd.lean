-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PeriodPairingUnitLattice.IntegralUpTo.of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:17:30.453491+00:00
-- url     : https://prove2.me/submissions/f2dee8dd-377b-43ee-97fd-4517b03a8d29

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_19.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodPairingUnitLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PeriodPairingUnitLattice
open Formalism.BasicNotions NumberField
variable {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (emb : LL →+* ℂ) (Pl : Rows.Places LL)
  (Λ Λ' : HLat LL) (per : Λ.V → Λ'.V → ℂ)
namespace GlobalTheory.IndefiniteRowSideFullHecke.PeriodPairingUnitLattice
namespace IntegralUpTo
theorem _root_.solution {n n' : ℕ} (h : IntegralUpTo emb Pl Λ Λ' per n) (hn : n ∣ n') :
    IntegralUpTo emb Pl Λ Λ' per n' := by
  obtain ⟨k, rfl⟩ := hn
  intro w x hx z hz y hy
  have h1 := (intW Pl w).mul_mem (natCast_mem (intW Pl w) k) (h w x hx z hz y hy)
  have e : ((n * k : ℕ) : LL) * y = (k : LL) * ((n : LL) * y) := by push_cast; ring
  rwa [e]
end IntegralUpTo
end GlobalTheory.IndefiniteRowSideFullHecke.PeriodPairingUnitLattice
