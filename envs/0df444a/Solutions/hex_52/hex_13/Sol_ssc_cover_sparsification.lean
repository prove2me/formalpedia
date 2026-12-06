-- Prove2me | solution 1 for ssc_cover_sparsification
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:06.161664+00:00
-- url     : https://prove2.me/submissions/739ccb10-d9b8-4aca-80a4-9c282da7e37b

import Theorems.hex_e5.hex_66.Thm_ssc_container_cover
import Theorems.hex_04.hex_22.Thm_ssc_canonical_downward
import Theorems.hex_92.hex_35.Thm_ssc_small_canonical
import Theorems.hex_0d.hex_88.Thm_ssc_binomial_tail
import Mathlib.Data.Finset.Max
import Theorems.hex_91.hex_8d.Thm_ssc_index_weights


theorem solution {n m k ell : ℕ} (sets : Fin m → Finset (Fin n))
    (hk : 0 < k) (hell : 0 < ell) (hrange : 2*(k*ell) ≤ n)
    (hsizes : ∀ i, (sets i).card ≤ k) :
    let d := (6*(n : ℝ)/(k*ell : ℕ))^k
    ∃ K : Ssc.Family m, (K.card : ℝ) < d^ell ∧
      (∀ C ∈ K, (C.card : ℝ) < 2*ell*d) ∧ ∀ r : ℕ,
      (∃ S : Finset (Fin m), Ssc.covered sets S = Finset.univ ∧ S.card ≤ r) ↔
      (∃ C ∈ K, ∃ T ⊆ C, Ssc.covered sets T = Finset.univ ∧ T.card ≤ r) := by
  classical
  dsimp only
  let d := (6*(n : ℝ)/(k*ell : ℕ))^k
  let fam : Ssc.Family m := Finset.univ.filter (Ssc.canonical sets)
  have member {S : Finset (Fin m)} : S ∈ fam ↔ Ssc.canonical sets S := by simp [fam]
  have downward : Ssc.Downward fam := fun _ hs _ ht =>
    member.mpr (ssc_canonical_downward sets (member.mp hs) ht)
  have hpos : 0 < k*ell := Nat.mul_pos hk hell
  have hden : (0 : ℝ) < (k*ell : ℕ) := by exact_mod_cast hpos
  have hle : (k*ell : ℕ) ≤ n := by omega
  have hreal : ((k*ell : ℕ) : ℝ) ≤ n := by exact_mod_cast hle
  have hd : 1 ≤ d := one_le_pow₀ ((one_le_div hden).mpr (by linarith))
  have raw := ssc_small_canonical sets hsizes fam (fun _ h => member.mp h) (ell := ell)
  have small : ((Ssc.small fam ell).card : ℝ) < d^ell := by
    calc
      _ ≤ (((Finset.range (k*ell+1)).sum (fun j => n.choose j) : ℕ) : ℝ) := by exact_mod_cast raw
      _ < (6*(n:ℝ)/(k*ell : ℕ))^(k*ell) := ssc_binomial_tail n (k*ell) hpos hle
      _ = _ := by rw [pow_mul]
  obtain ⟨K, hknum, hsize, hkeep⟩ := ssc_container_cover fam d downward hell hd small
  refine ⟨K, hknum, hsize, fun r => ⟨?_, ?_⟩⟩
  · rintro ⟨S, hcover, hbudget⟩
    let V : Ssc.Family m := Finset.univ.filter (fun T => Ssc.covered sets T = Finset.univ)
    have memV {T : Finset (Fin m)} : T ∈ V ↔ Ssc.covered sets T = Finset.univ := by simp [V]
    obtain ⟨T, hT, hopt⟩ := V.exists_min_image (fun T => T.sum Ssc.indexWeight)
      ⟨S, memV.mpr hcover⟩
    have can : Ssc.canonical sets T := fun R hR => hopt R (memV.mpr (hR.trans (memV.mp hT)))
    obtain ⟨C, hC, hTC⟩ := hkeep T (member.mpr can)
    refine ⟨C, hC, T, hTC, memV.mp hT, le_trans ?_ hbudget⟩
    exact le_of_not_gt (fun h => (not_lt_of_ge (hopt S (memV.mpr hcover)))
      ((ssc_index_weights m).2 S T h))
  · rintro ⟨_, _, T, _, hT, hcard⟩
    exact ⟨T, hT, hcard⟩
