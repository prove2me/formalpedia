-- Prove2me | solution 1 for GlobalTheory.ColPeriod.volq_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:11:23.297893+00:00
-- url     : https://prove2.me/submissions/b582d7e0-5946-4992-9b64-95eda53a7c1b

import Mathlib
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_60.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_VolqExistsPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod
open NumberField IsDedekindDomain Formalism.L2.Col GlobalTheory.TopStep
namespace GlobalTheory.ColPeriod
theorem _root_.solution {G : Type} [Group G] (H : Subgroup G) {q k : ℕ} (hq : q.Prime) (h : ∀ g : G, g ^ q ^ k ∈ H) :
    H.index = 0 ∨ ∃ e : ℕ, H.index = q ^ e := by
  by_cases h0 : H.index = 0
  · exact Or.inl h0
  right
  haveI : H.FiniteIndex := ⟨h0⟩
  haveI := Fact.mk hq
  have hp : IsPGroup q (G ⧸ H.normalCore) := by
    intro g
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    intro b
    have := h (b * g * b⁻¹)
    rwa [conj_pow] at this
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hp
  have hd : H.index ∣ q ^ e := by
    rw [← he]
    exact Subgroup.index_dvd_of_le H.normalCore_le
  obtain ⟨e', -, he'⟩ := (Nat.dvd_prime_pow hq).1 hd
  exact ⟨e', he'⟩
end GlobalTheory.ColPeriod
