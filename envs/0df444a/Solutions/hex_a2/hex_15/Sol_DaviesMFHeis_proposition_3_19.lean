-- Prove2me | solution 1 for DaviesMFHeis.proposition_3_19
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T23:47:58.82724+00:00
-- url     : https://prove2.me/submissions/2d0fb6b5-014b-4531-b957-4c3df6cbfd9f

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Theorems.hex_fb.hex_af.Thm_DaviesMFHeis_rank_spectrum_zero_weight
import Theorems.hex_d1.hex_04.Thm_DaviesMFHeis_invariant_sector_rayleigh_minimum
import Theorems.hex_c0.hex_5b.Thm_DaviesMFHeis_observation_3_16
import Theorems.hex_f5.hex_60.Thm_DaviesMFHeis_proposition_F_7


open DaviesMFHeis MFHeisGibbs

theorem solution (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) (ℓ ℓ' : ℕ)
    (hℓ : 1 ≤ ℓ) (hℓℓ' : ℓ ≤ ℓ') :
    minSpecOn (Lloc β n) (Asec n ℓ) ≤ minSpecOn (Lloc β n) (Asec n ℓ') := by
  have rep (k : ℕ) : minSpecOn (Lloc β n) (Asec n k) = rayleighInf β (Lloc β n) (Asec2 n k 0) := by
    calc
      _ = minSpecOn (Lloc β n) (Asec2 n k 0) :=
        congrArg (fun s : Set ℂ ↦ sInf ((fun z : ℂ ↦ ((-z.re : ℝ) : EReal)) '' s))
          (rank_spectrum_zero_weight n k β)
      _ = _ := invariant_sector_rayleigh_minimum n β hβ _ (observation_3_16 β hβ n hn k 0)
  rw [rep,rep]
  induction ℓ', hℓℓ' using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact ih.trans ((proposition_F_7 β hβ n hn k (hℓ.trans hk)).1 0 0 (by simp only [abs_zero]; omega) (by simp))
