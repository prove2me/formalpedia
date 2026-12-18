-- Prove2me | solution 1 for SelectiveDisclosure.recvInfo_full_length
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:08:42.554546+00:00
-- url     : https://prove2.me/submissions/973a8733-1c24-441f-9edb-fd6f4f6eb4e7

import Mathlib
import Definitions.hex_a1.hex_f4.Def_SelectiveDisclosure_Play

namespace SelectiveDisclosure

namespace RFL

open Play

variable {Θ : Type*}

theorem disclosed_length_le (hs : Hist Θ) (D : Finset ℕ) :
    (disclosed hs D).length ≤ hs.length := by
  cases hs with
  | nil => simp [disclosed]
  | cons x r =>
    simp only [disclosed, List.length_cons, List.length_map, add_le_add_iff_right]
    exact (List.length_filter_le _ _).trans (by simp)

theorem disclosed_full {hs : Hist Θ} {D : Finset ℕ}
    (hl : (disclosed hs D).length = hs.length) :
    disclosed hs D = hs ∧ ∀ i ∈ Finset.Icc 1 (hs.length - 1), i ∈ D := by
  cases hs with
  | nil => simp [disclosed]
  | cons x r =>
    simp only [disclosed, List.length_cons, List.length_map, add_left_inj] at hl ⊢
    have hl' : (List.filter (fun y => decide (y.2 ∈ D)) (r.zipIdx 1)).length =
        (r.zipIdx 1).length := by rw [hl, List.length_zipIdx]
    have hall := List.length_filter_eq_length_iff.1 hl'
    refine ⟨?_, ?_⟩
    · congr 1
      rw [List.filter_eq_self.2 hall]
      exact List.zipIdx_map_fst 1 r
    · intro i hi
      simp only [Finset.mem_Icc, Nat.add_sub_cancel] at hi
      have hmem : (r[i - 1]'(by omega), i) ∈ r.zipIdx 1 := by
        rw [List.mem_zipIdx_iff_le_and_getElem?_sub]
        refine ⟨hi.1, ?_⟩
        simp only [List.getElem?_eq_getElem (show i - 1 < r.length by omega)]
      have := hall _ hmem
      simpa using this

end RFL

end SelectiveDisclosure

open SelectiveDisclosure SelectiveDisclosure.Play in
theorem solution {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (p : PMF ℕ) (N : ℕ)
    (hmax : ∀ t, N < t → p t = 0) (h : Hist Θ) (hl : h.length = N + 1) (P : Play Θ)
    (hP : P ∈ Play.recvInfo p h) :
    P.t = N ∧ P.hs = h ∧ P.D = Finset.Icc 1 N := by
  obtain ⟨hF, hd⟩ := hP
  have h1 := RFL.disclosed_length_le P.hs P.D
  rw [hd, hl] at h1
  have h2 := hF.2.2.1
  have htN : P.t ≤ N := by
    by_contra hc
    exact hF.1 (hmax _ (by omega))
  have hlen : P.hs.length = N + 1 := by omega
  have hfull := RFL.disclosed_full (hs := P.hs) (D := P.D) (by rw [hd, hl, hlen])
  refine ⟨by omega, hfull.1.symm.trans hd, ?_⟩
  apply Finset.Subset.antisymm
  · have := hF.2.2.2.2; rwa [hlen, Nat.add_sub_cancel] at this
  · intro i hi; exact hfull.2 i (by rwa [hlen, Nat.add_sub_cancel])
