-- Prove2me | solution 1 for NielsenSemitaLogic.contraction_discharges_boundary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:20:28.886085+00:00
-- url     : https://prove2.me/submissions/70377f6d-d9b4-4eeb-bd68-d20da8f4d586

import Mathlib
import Definitions.hex_06.hex_b7.Def_NS_LevinCover
import Definitions.hex_6e.hex_b5.Def_NS_Encoding
import Definitions.hex_04.hex_d8.Def_NS_Charge
open NielsenSemitaLogic
theorem solution {X : Type} {L : LevinCover X}
    {E : SATEncoding L} {C : CompactClosure E} {H : HopfCharge E}
    (S : ContractionSpectrum E H)
    (h_contract : ∀ x ∈ C.F, (∀ φ : X, E.encode φ ≠ x) → S.eigMod x < 1) :
    AllBoundaryCharged E C H := by
  intro x hx hne
  have h := h_contract x hx hne
  have hpos : 0 < 1 - S.eigMod x := by linarith
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hpos
  exact ⟨q, S.contraction_gives_charge x q (by linarith)⟩
