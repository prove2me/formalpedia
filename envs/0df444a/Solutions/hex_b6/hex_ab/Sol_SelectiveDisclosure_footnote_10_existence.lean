-- Prove2me | solution 1 for SelectiveDisclosure.footnote_10_existence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:29:05.634718+00:00
-- url     : https://prove2.me/submissions/3db81f5f-bfdb-4087-beb5-b22f81899242

import Theorems.hex_fd.hex_7f.Thm_SelectiveDisclosure_footnote_10_existence_unbounded
import Theorems.hex_9a.hex_f2.Thm_SelectiveDisclosure_footnote_10_existence_unbounded_zero
import Theorems.hex_d9.hex_72.Thm_SelectiveDisclosure_footnote_10_existence_bounded
import Theorems.hex_06.hex_37.Thm_SelectiveDisclosure_pebe_exists_no_additional

open MeasureTheory

theorem solution {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    [Nonempty A] (E : SelectiveDisclosure.Environment Θ A) (hA1 : E.Assumption1)
    (σstar : ProbabilityMeasure (SelectiveDisclosure.Belief Θ)) (hA2 : E.IsUniqueOptimal σstar) :
    (∀ π : SelectiveDisclosure.Belief Θ, SelectiveDisclosure.Induces σstar π →
      E.StronglyCredible (π : Θ → ℝ)) →
    ∀ p : PMF ℕ, ∃ (σs : SelectiveDisclosure.SenderStrategy Θ)
      (α : SelectiveDisclosure.ReceiverStrategy Θ A)
      (ν : SelectiveDisclosure.ConditionalLaw (SelectiveDisclosure.Play Θ)),
      SelectiveDisclosure.IsPEBE E p σs α ν ∧ SelectiveDisclosure.senderPayoff E p σs α = E.Vbar := by
  intro hSC p
  by_cases hunb : ∀ n, ∃ t, n ≤ t ∧ p t ≠ 0
  · by_cases hp0 : p 0 = 0
    · exact SelectiveDisclosure.footnote_10_existence_unbounded_zero E hA1 σstar hA2 hSC p hp0 hunb
    · exact SelectiveDisclosure.footnote_10_existence_unbounded E hA1 σstar hA2 hSC p hp0 hunb
  · push_neg at hunb
    obtain ⟨n, hn⟩ := hunb
    have hex : ∃ M, ∀ t, M < t → p t = 0 := ⟨n, fun t ht => hn t ht.le⟩
    classical
    set M := Nat.find hex with hMdef
    have hM : ∀ t, M < t → p t = 0 := Nat.find_spec hex
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · -- p = pure 0
      have hp : p = PMF.pure 0 := by
        have hsum : ∑' t, p t = 1 := p.tsum_coe
        rw [tsum_eq_single 0 (fun t ht => hM t (by omega))] at hsum
        ext t
        rcases Nat.eq_zero_or_pos t with rfl | ht
        · simp [hsum]
        · rw [hM t (by omega), PMF.pure_apply, if_neg (by omega)]
      subst hp
      exact SelectiveDisclosure.pebe_exists_no_additional E σstar hA2
    · have hpM : p M ≠ 0 := by
        intro hz
        have hmin := Nat.find_min hex (show M - 1 < M by omega)
        apply hmin
        intro t ht
        rcases Nat.lt_or_ge M t with h | h
        · exact hM t h
        · have : t = M := by omega
          rw [this]; exact hz
      exact SelectiveDisclosure.footnote_10_existence_bounded E hA1 σstar hA2 hSC p M hpos hpM hM
