-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.inj_stage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:06:57.33897+00:00
-- url     : https://prove2.me/submissions/2b1e1f8c-5c5a-4266-a8ab-ff6afe485f62

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Theorems.hex_2d.hex_9e.Thm_CrystallineSemistableComparison_Auxfm_inj_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfm
variable {R : Type} [CommRing R] {K : DCx.{w} R} {L : DCx.{w'} R}
namespace CrystallineSemistableComparison.Auxfm
theorem _root_.solution (φ : DCx.Hom K L (RingHom.id R)) (s : R) (m : ℕ)
    (hS : ∀ p q, p + q + 1 = m + 1 → SurjUpTo s ((φ.col p).mapH q))
    (hI : ∀ p q, p + q = m + 1 → InjUpTo s ((φ.col p).mapH q))
    (x : ∀ p q, K.X p q) (hx : x ∈ K.T (m + 1)) (hDx : K.D x = 0)
    (z : ∀ p q, L.X p q) (hz : z ∈ L.T m) (hΦx : Φ φ x = L.D z) :
    ∀ k, k ≤ m + 1 → ∃ g ∈ Bf K (m + 1), ∃ t ∈ L.T m, Sup K k (s ^ (2 * k) • x - g) ∧
      Φ φ (s ^ (2 * k) • x - g) = L.D t ∧ Sup L k t := by
  intro k
  induction k with
  | zero => intro _; exact ⟨0, Submodule.zero_mem _, z, hz, fun p q h => absurd h (Nat.not_lt_zero _),
      by simp [hΦx], fun p q h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨g, hg, t, ht, he, hΦ, htk⟩ := ih (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m - k, by omega⟩
    exact inj_step φ s k j (hS k j (by omega)) (hI k (j + 1) (by omega)) x hx hDx g hg t ht he hΦ htk
end CrystallineSemistableComparison.Auxfm
