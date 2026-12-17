-- Prove2me | solution 1 for BorgersOpenQuestion.claim_ud_inf_largest
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:31:17.665781+00:00
-- url     : https://prove2.me/submissions/f63adc37-7ca4-4368-a77f-360e6dc322af

import Mathlib
import Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model
import Definitions.hex_3e.hex_50.Def_BorgersOpenQuestion_Dominance
import Definitions.hex_f9.hex_14.Def_BorgersOpenQuestion_NonDomination

universe u
open BorgersOpenQuestion

theorem solution {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (hI : 2 ≤ Fintype.card I) (hZ : 2 ≤ Fintype.card Z)
    {S : I → Type u} (hS : ∀ i, Finite (S i)) (g : ((i : I) → S i) → Lottery Z)
    (u : I → Z → ℝ) :
    HasNonDominationProperty g u (fun i => ⋂ k : ℕ, udk g u (k + 1) i) ∧
      ∀ T : (i : I) → Set (S i), HasNonDominationProperty g u T →
        Set.pi Set.univ T ⊆ UDInf g u := by
  classical
  let A := udk g u
  have dec : Antitone A := antitone_nat_of_succ_le fun k i si h => h.1
  obtain ⟨n, hn⟩ := exists_minimalFor_of_wellFoundedLT (fun _ : ℕ => True) A ⟨0, trivial⟩
  have sub (k : ℕ) : A n ≤ A k := by
    rcases le_total n k with h | h
    · exact hn.2 trivial (dec h)
    · exact dec h
  have eqA : (fun i => ⋂ k : ℕ, udk g u (k+1) i) = A n := by
    funext i
    ext si
    constructor
    · intro h
      exact dec (Nat.le_succ n) i (Set.mem_iInter.mp h n)
    · intro h
      exact Set.mem_iInter.mpr fun k => sub (k+1) i h
  constructor
  · rw [eqA]
    intro i si h
    exact (sub (n+1) i h).2
  · intro T hT s hs i _
    have incl (k : ℕ) : ∀ j, T j ⊆ A k j := by
      induction k with
      | zero => exact fun _ _ _ => trivial
      | succ k ih =>
        intro j sj hj
        refine ⟨ih j hj, ?_⟩
        rintro ⟨t, ht⟩
        exact hT j sj hj ⟨t, fun r hr => ht r fun l hl => ih l (hr l hl)⟩
    exact Set.mem_iInter.mpr fun k => incl (k+1) i (hs i trivial)
