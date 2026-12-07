-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_4_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T18:18:30.662593+00:00
-- url     : https://prove2.me/submissions/42c01a10-4d7e-4bed-b3c3-5e1939c943e0

import Definitions.hex_be.hex_24.Def_RamanujanLostNotebook_PartI_ch09_ch09G
import Definitions.hex_6e.hex_1b.Def_RamanujanLostNotebook_PartI_ch09_ch09GTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Theorems.hex_92.hex_d7.Thm_RamanujanLostNotebook_PartI_entry_9_4_2
import Definitions.hex_85.hex_6a.Def_RNotes_PartII_Chapter06_Entry_6_3_2_Auxiliary
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_4_4`

Title: Even-index product denominator.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.4.4, p. 233, eq. (9.4.5).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
set_option maxHeartbeats 2000000 in
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((q ^ (n * ((2 * n) - 1))) / (qPoch (-q) q (2 * n)))) ∧
    Summable (ch09GTerm q 1) ∧
    (2 - (∑' n : ℕ, ((q ^ (n * ((2 * n) - 1))) / (qPoch (-q) q (2 * n))))) = (ch09G q 1) := by
  obtain ⟨hs, hg, heq⟩ := entry_9_4_2 q hq
  let f : ℕ → ℂ := fun n => (-1 : ℂ)^n * q^(n*(n+1)/2) / qPoch (-q) q n
  let t : ℕ → ℂ := fun n => q^(n*(2*n-1)) / qPoch (-q) q (2*n)
  change Summable f at hs
  change (∑' n, f n) = ch09G q 1 at heq
  have h0 : f 0 = 1 := by simp [f, qPoch]
  have ht0 : t 0 = 1 := by simp [t, qPoch]
  have hstep (n : ℕ) : t (n+1) = -(f (2*n+1) + f (2*n+2)) := by
    have hidx : 2*(n+1) = 2*n+2 := by omega
    have hsub : 2*n+2-1 = 2*n+1 := by omega
    have htri : (2*n+1)*(2*n+1+1)/2 = (n+1)*(2*n+1) := by
      rw [show (2*n+1)*(2*n+1+1) = ((n+1)*(2*n+1))*2 by ring]
      omega
    have htri' : (2*n+2)*(2*n+2+1)/2 =
        (n+1)*(2*n+1)+(2*n+2) := by
      rw [show (2*n+2)*(2*n+2+1) = ((n+1)*(2*n+1)+(2*n+2))*2 by ring]
      omega
    have hp (m : ℕ) : qPoch (-q) q m ≠ 0 := by
      unfold qPoch
      rw [← RNotes.finiteQPoch_eq_prod_range]
      exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-q) q
        (by simpa only [norm_neg] using hq) hq m
    have hrec : qPoch (-q) q (2*n+2) =
        qPoch (-q) q (2*n+1)*(1+q^(2*n+2)) := by
      unfold qPoch
      rw [Finset.prod_range_succ, pow_succ q (2*n+1)]
      ring
    have hfac : 1+q^(2*n+2) ≠ 0 := by
      intro hz
      apply hp (2*n+2)
      rw [hrec, hz, mul_zero]
    have hsign : (-1 : ℂ)^(2*n) = 1 := by rw [pow_mul]; norm_num
    have hodd : (-1 : ℂ)^(2*n+1) = -1 := by
      rw [pow_succ, hsign, one_mul]
    have heven : (-1 : ℂ)^(2*n+2) = 1 := by
      rw [show 2*n+2 = (2*n+1)+1 by omega, pow_succ, hodd]
      norm_num
    dsimp only [t, f]
    rw [hidx, hsub, htri, htri', pow_add q, hodd, heven, hrec]
    field_simp [hp (2*n+1), hfac]
    <;> ring
  have ho : Summable (fun n : ℕ => f (2*n+1)) :=
    hs.comp_injective (fun x y hxy => by omega)
  have he : Summable (fun n : ℕ => f (2*n+2)) :=
    hs.comp_injective (fun x y hxy => by omega)
  have htail : Summable (fun n : ℕ => t (n+1)) :=
    (ho.add he).neg.congr (fun n => (hstep n).symm)
  have ht : Summable t := (summable_nat_add_iff 1).mp htail
  refine ⟨ht, hg, ?_⟩
  change 2 - (∑' n, t n) = ch09G q 1
  have hshift : Summable (fun n : ℕ => f (n+1)) :=
    hs.comp_injective (fun x y hxy => by omega)
  have hpair : (∑' n, f (n+1)) =
      (∑' n, f (2*n+1)) + (∑' n, f (2*n+2)) := by
    exact (tsum_even_add_odd (f := fun n : ℕ => f (n+1)) ho he).symm
  have hsumt : (∑' n, t n) =
      1 - ((∑' n, f (2*n+1)) + (∑' n, f (2*n+2))) := by
    calc
      _ = t 0 + (∑' n, t (n+1)) := tsum_eq_zero_add' htail
      _ = 1 + (∑' n, -(f (2*n+1) + f (2*n+2))) := by
        rw [ht0]
        exact congrArg (fun z : ℂ => 1 + z) (tsum_congr hstep)
      _ = _ := by rw [tsum_neg, ho.tsum_add he, sub_eq_add_neg]
  have hsumf : (∑' n, f n) =
      1 + ((∑' n, f (2*n+1)) + (∑' n, f (2*n+2))) := by
    calc
      _ = f 0 + (∑' n, f (n+1)) := tsum_eq_zero_add' hshift
      _ = _ := by rw [h0, hpair]
  rw [hsumt, ← heq, hsumf]
  ring
