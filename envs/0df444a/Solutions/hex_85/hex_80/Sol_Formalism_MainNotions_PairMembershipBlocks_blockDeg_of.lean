-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.blockDeg_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T01:41:08.751864+00:00
-- url     : https://prove2.me/submissions/e5752758-d3a8-453d-9f0b-c08b228ac38a

import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aGeneratorProducts
import Definitions.hex_9d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlanePairsOnBlocksAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)

theorem solution (dd : Fin n' → ℕ) (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ)
    (mo : TV n' (m + 1) →₀ ℕ) (h1 : InLow Fr p hk nL rho mo) (h2 : InBlock Fr p hk nL dPl dNo mo)
    (h3 : ∀ t, ∑ c, mo (t, c) = dd t) : BlockDeg Fr p nL dd rho dPl dNo := by
  intro x
  rw [← h3]
  set t := posOf n' (posTL Fr x)
  have hsum : ∑ c : Fin (m + 1), mo (t, c) = ∑ c : Fin (r + K), mo (t, Fin.cast hk.symm c) := by
    exact (Fintype.sum_equiv (finCongr hk) _ _ (fun c => by simp [finCongr])).trans rfl
  rw [hsum, Fin.sum_univ_add, Fin.sum_univ_add]
  obtain ⟨hl1, hl2⟩ := h1
  obtain ⟨hb1, hb2⟩ := h2
  rw [← hb1 x, ← hb2 x, mul_add, Finset.mul_sum, Finset.mul_sum]
  have e1 : ∀ a : Fin r, mo (t, Fin.cast hk.symm (Fin.castAdd K a)) =
      rho (x, Fin.castAdd K a) + lowP Fr p x * (mo (plVar Fr hk nL x a) / lowP Fr p x) := by
    intro a
    rw [← hl1 x a]
    exact (Nat.mod_add_div _ _).symm
  have e2 : ∀ b : Fin K, mo (t, Fin.cast hk.symm (Fin.natAdd r b)) =
      rho (x, Fin.natAdd r b) + lowP Fr p x * (mo (noVar Fr hk nL x b) / lowP Fr p x) := by
    intro b
    rw [← hl2 x b]
    exact (Nat.mod_add_div _ _).symm
  rw [Finset.sum_congr rfl (fun a _ => e1 a), Finset.sum_congr rfl (fun b _ => e2 b),
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring
