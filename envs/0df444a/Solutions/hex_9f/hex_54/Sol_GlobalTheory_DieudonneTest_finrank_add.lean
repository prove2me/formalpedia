-- Prove2me | solution 1 for GlobalTheory.DieudonneTest.finrank_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:01:31.985278+00:00
-- url     : https://prove2.me/submissions/a5c3c657-2be3-4e9c-b063-100fb359e2ae

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_1d.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SettingInhabited_bf38ba281c486211

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal CategoryTheory Opposite Function
open GlobalTheory GlobalTheory.DieudonneTest
open PDivGroup Sandwich Dieudonne
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
namespace GlobalTheory.DieudonneTest
theorem _root_.solution [IsDomain O] {ε : PreTilt O p} (h : CovariantDieudonneAt ε)
    (G : PDivGroup p O) :
    Module.finrank O G.dual.omega + Module.finrank O G.Lie = G.height := by
  obtain ⟨M, H, ψ, r, ι, π, -, -, -, -, -, -, hex, -, -, hf, -⟩ := h
  obtain ⟨⟨-, h2, h3⟩, -, -⟩ := hf G
  obtain ⟨hι, he, hπ⟩ := hex G
  have h4 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (π G))
  rw [((π G).quotKerEquivOfSurjective hπ).finrank_eq, he.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj hι, h3] at h4
  omega
end GlobalTheory.DieudonneTest
