-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_5_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:23:20.397675+00:00
-- url     : https://prove2.me/submissions/3f4c1515-4abc-4726-b3a0-0fa653ad7386

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_30.hex_c7.Def_RNotes_PartI_Chapter12_Entry_12_5_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_5_2`

Title: Two mock theta series sum to a classical theta quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.5.2, p. 280, eq. (12.5.2).
Follows from: `RNotes.PartI.Chapter12.Entry_12_5_2.entry_12_5_2 (q) : RNotes.PartI.Chapter12.entry_12_5_2 q`, display (12.5.2), statement def `RNotes.PartI.Chapter12.entry_12_5_2` (hypothesis `domain q`).
Difference: the node's nonvanishing hypotheses `hd*` are extra (not needed by the rnote theorem).
Difference: the node adds `Summable` conjuncts for its series; the rnote theorem is only the `tsum` equation, so summability must be proved separately.
Difference: the rnote statement uses the recursive `RNotes.Upstream.finiteQPoch`; platform `qPoch` is a `Finset.range` product; they are equal by `RNotes.finiteQPoch_eq_prod_range`.
Difference: statement-layer `RNotes.PartI.Chapter12.phi` sums `q ^ (n ^ 2)` with an integer exponent (zpow); platform `thetaPhi` uses `n.natAbs ^ 2`; termwise equal. `RNotes.PartI.Chapter12.psi` has the same formula as `thetaPsi`.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped Topology

private theorem entry1252_poch (a b : ℂ) (n : ℕ) :
    qPoch a b n = RNotes.Upstream.finiteQPoch a b n :=
  (RNotes.finiteQPoch_eq_prod_range a b n).symm

private theorem entry1252_phi (q : ℂ) :
    RNotes.PartI.Chapter12.phi q = thetaPhi q := by
  unfold RNotes.PartI.Chapter12.phi thetaPhi
  apply tsum_congr
  intro n
  have he : n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    rcases Int.natAbs_eq n with h | h
    · exact congrArg (fun x : ℤ => x ^ 2) h
    · calc
        n ^ 2 = (-((n.natAbs : ℤ))) ^ 2 :=
          congrArg (fun x : ℤ => x ^ 2) h
        _ = _ := neg_sq _
  rw [he, zpow_natCast]

private theorem entry1252_psi (q : ℂ) :
    RNotes.PartI.Chapter12.psi q = thetaPsi q := rfl

private theorem entry1252_summable_quotient (q : ℂ) (hq : ‖q‖ < 1)
    (k : ℕ → ℕ) (hk : ∀ n, n ≤ k n)
    (u v : ℕ → ℂ) (U V : ℂ)
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V))
    (hV : V ≠ 0) :
    Summable (fun n => u n * q ^ (k n) / v n) := by
  have hdiv : Tendsto (u / v) atTop (𝓝 (U / V)) := hu.div hv hV
  have he : u / v = (fun n => u n / v n) := rfl
  rw [he] at hdiv
  have hs : Summable (fun n : ℕ => q ^ (k n) * (u n / v n)) :=
    RNotes.PartI.Chapter12.PF.summable_pow_mul_of_tendsto
      (q := q) hq (k := k) hk (f := fun n => u n / v n) (L := U / V) hdiv
  refine hs.congr ?_
  intro n
  change q ^ (k n) * (u n / v n) = u n * q ^ (k n) / v n
  simp only [div_eq_mul_inv] <;> ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology
set_option maxHeartbeats 1000000 in
theorem solution (q : ℂ) (hq : ‖q‖ < 1)
    (hd0 : ∀ n : ℕ, (qPoch ((-(q ^ 4))) ((q ^ 4)) (n)) ≠ 0)
    (hd1 : ∀ n : ℕ, (qPoch ((-(q ^ 2))) ((q ^ 4)) ((n + 1))) ≠ 0)
    (hd2 : (thetaPsi ((-(q ^ 2)))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => (((qPoch ((-(q ^ 2))) ((q ^ 4)) (n)) * (q ^ (2 * (n ^ 2)))) / ((qPoch ((-(q ^ 4))) ((q ^ 4)) (n)) ^ 2))
    let s1 : ℕ → ℂ := fun n => (((qPoch ((-q)) (q) ((2 * n))) * (q ^ (n + 1))) / (qPoch ((-(q ^ 2))) ((q ^ 4)) ((n + 1))))
    Summable s0 ∧ Summable s1 ∧
      ((∑' n : ℕ, s0 n) + (4 * (∑' n : ℕ, s1 n))) = (((thetaPhi (q)) ^ 2) / (thetaPsi ((-(q ^ 2))))) := by
  have h4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hB : RNotes.qPochhammerInfinity (-(q ^ 4)) (q ^ 4) ≠ 0 := by
    apply RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ h4
    intro n
    simpa only [entry1252_poch] using hd0 n
  have hA : RNotes.qPochhammerInfinity (-(q ^ 2)) (q ^ 4) ≠ 0 := by
    apply RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ h4
    intro n
    cases n with
    | zero =>
      simpa only [RNotes.Upstream.finiteQPoch_zero] using
        (one_ne_zero : (1 : ℂ) ≠ 0)
    | succ n =>
      simpa only [entry1252_poch, Nat.succ_eq_add_one] using hd1 n
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_add_atTop_nat 1
  have hdouble : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    exact eventually_atTop.2 ⟨b, fun n hn => by omega⟩
  have tA : Tendsto (fun n : ℕ => RNotes.Upstream.finiteQPoch (-(q ^ 2)) (q ^ 4) n)
      atTop (𝓝 (RNotes.qPochhammerInfinity (-(q ^ 2)) (q ^ 4))) :=
    RNotes.tendsto_finiteQPoch_atTop _ _ h4
  have tB : Tendsto (fun n : ℕ => RNotes.Upstream.finiteQPoch (-(q ^ 4)) (q ^ 4) n)
      atTop (𝓝 (RNotes.qPochhammerInfinity (-(q ^ 4)) (q ^ 4))) :=
    RNotes.tendsto_finiteQPoch_atTop _ _ h4
  have tB2 : Tendsto
      (fun n : ℕ => (RNotes.Upstream.finiteQPoch (-(q ^ 4)) (q ^ 4) n) ^ 2)
      atTop (𝓝 ((RNotes.qPochhammerInfinity (-(q ^ 4)) (q ^ 4)) ^ 2)) := by
    have ht : Tendsto
        (fun n : ℕ => RNotes.Upstream.finiteQPoch (-(q ^ 4)) (q ^ 4) n *
          RNotes.Upstream.finiteQPoch (-(q ^ 4)) (q ^ 4) n)
        atTop (𝓝 (RNotes.qPochhammerInfinity (-(q ^ 4)) (q ^ 4) *
          RNotes.qPochhammerInfinity (-(q ^ 4)) (q ^ 4))) :=
      tB.mul tB
    simpa only [pow_two] using ht
  have tAs : Tendsto
      (fun n : ℕ => RNotes.Upstream.finiteQPoch (-(q ^ 2)) (q ^ 4) (n + 1))
      atTop (𝓝 (RNotes.qPochhammerInfinity (-(q ^ 2)) (q ^ 4))) :=
    tA.comp hshift
  have tC : Tendsto (fun n : ℕ => RNotes.Upstream.finiteQPoch (-q) q (2 * n))
      atTop (𝓝 (RNotes.qPochhammerInfinity (-q) q)) :=
    (RNotes.tendsto_finiteQPoch_atTop (-q) q hq).comp hdouble
  have hk0 (n : ℕ) : n ≤ 2 * (n ^ 2) := by
    by_cases hn : n = 0
    · simp [hn]
    · have hn1 : 1 ≤ n := by omega
      have hnn : n * 1 ≤ n * n := Nat.mul_le_mul_left n hn1
      rw [mul_one] at hnn
      rw [pow_two]
      omega
  dsimp only
  simp only [entry1252_poch]
  refine ⟨?_, ?_, ?_⟩
  · exact entry1252_summable_quotient q hq (fun n => 2 * (n ^ 2)) hk0
      (fun n => RNotes.Upstream.finiteQPoch (-(q ^ 2)) (q ^ 4) n)
      (fun n => (RNotes.Upstream.finiteQPoch (-(q ^ 4)) (q ^ 4) n) ^ 2)
      (RNotes.qPochhammerInfinity (-(q ^ 2)) (q ^ 4))
      ((RNotes.qPochhammerInfinity (-(q ^ 4)) (q ^ 4)) ^ 2)
      tA tB2 (pow_ne_zero 2 hB)
  · exact entry1252_summable_quotient q hq (fun n => n + 1) (fun n => Nat.le_succ n)
      (fun n => RNotes.Upstream.finiteQPoch (-q) q (2 * n))
      (fun n => RNotes.Upstream.finiteQPoch (-(q ^ 2)) (q ^ 4) (n + 1))
      (RNotes.qPochhammerInfinity (-q) q)
      (RNotes.qPochhammerInfinity (-(q ^ 2)) (q ^ 4))
      tC tAs hA
  · have H := RNotes.PartI.Chapter12.Entry_12_5_2.entry_12_5_2 q
    unfold RNotes.PartI.Chapter12.entry_12_5_2 at H
    simpa only [entry1252_phi, entry1252_psi] using H hq
