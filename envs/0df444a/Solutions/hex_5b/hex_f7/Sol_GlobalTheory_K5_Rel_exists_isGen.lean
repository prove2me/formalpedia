-- Prove2me | solution 1 for GlobalTheory.K5.Rel.exists_isGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:43:34.451549+00:00
-- url     : https://prove2.me/submissions/dfe019a3-1d71-4922-b428-025b09a932cb

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTower
import Definitions.hex_f7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteGaloisApproximation
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutAll
import Theorems.hex_ff.hex_72.Thm_GlobalTheory_K5_Rel_exists_aut_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Rel
open GlobalTheory.K5 GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable {T : Tower p Ω} {m s : ℕ} {τ γ : Gal p Ω}
namespace GlobalTheory.K5.Rel
theorem _root_.solution (hΩ : IsClo p Ω) (T : Tower p Ω) (m s : ℕ) (hm : 1 ≤ m) :
    ∃ τ γ : Gal p Ω, IsGen T m s τ γ := by
  have hp : p.Prime := Fact.out
  obtain ⟨τ, hτ⟩ := exists_aut_all hΩ T 1 (p ^ s) hp.not_dvd_one
  obtain ⟨γ, hγ⟩ := exists_aut_all hΩ T (1 + p ^ m) 0 (by
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self p (by omega))).1 h))
  exact ⟨τ, γ, fun n => by simpa using (hτ n).1, fun n => (hτ n).2, fun n => (hγ n).1,
    fun n => by simpa using (hγ n).2⟩
end GlobalTheory.K5.Rel
