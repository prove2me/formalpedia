-- Prove2me | solution 1 for Noba2021.Bridges.wideEpisodeCashCountLower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:58:50.426007+00:00
-- url     : https://prove2.me/submissions/6c6db0ea-48b0-4763-93f3-11028ea7e950

import Theorems.hex_b8.hex_0e.Thm_Noba2021_Bridges_countOfMonotoneClockPrefix
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (L R : ℝ≥0 → ℝ) (ε : ℝ) (hε : 0<ε)
    (hL : Monotone L) (hR : Monotone R) (hL0 : 0≤L 0) (hR0 : 0≤R 0)
    (U D : ℕ → WithTop ℝ≥0)
    (h : ∀ i, U i≤D i ∧ D i≤U (i+1))
    (hf : ∀ t : ℝ≥0, ∃ n, (t:WithTop ℝ≥0)<U n)
    (hu : ∀ (i : ℕ) (s : ℝ≥0), U i=(s:WithTop ℝ≥0) → L s-R s=ε)
    (hd : ∀ (i : ℕ) (s : ℝ≥0), D i=(s:WithTop ℝ≥0) → L s-R s=0) :
    ∀ t : ℝ≥0,
      (∑' i, if U i≤(t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ≤ ENNReal.ofReal (L t/ε) ∧
      (∑' i, if D i≤(t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ≤ ENNReal.ofReal (R t/ε) := by
  have hU : Monotone U := monotone_nat_of_le_succ (fun i => (h i).1.trans (h i).2)
  have hD : Monotone D :=
    monotone_nat_of_le_succ (fun i => (h i).2.trans (h (i+1)).1)
  have H (i : ℕ) :
      ∀ s : ℝ≥0, U i=(s:WithTop ℝ≥0) → ((i:ℝ)+1)*ε≤L s := by
    induction i with
    | zero =>
      intro s hs
      have hh := hu 0 s hs
      have hR' := hR0.trans (hR (zero_le (a:=s)))
      push_cast
      linarith
    | succ i ih =>
      intro v hv
      have hDtop : D i ≠ ⊤ := by
        intro hT
        have hK := (h i).2
        rw [hT,hv] at hK
        exact (WithTop.coe_lt_top v).not_ge hK
      cases hDr : D i with
      | top => exact (hDtop hDr).elim
      | coe r =>
        have hUtop : U i ≠ ⊤ := by
          intro hT
          have hK := (h i).1
          rw [hT,hDr] at hK
          exact (WithTop.coe_lt_top r).not_ge hK
        cases hUs : U i with
        | top => exact (hUtop hUs).elim
        | coe s =>
          have hsr : s≤r := by exact WithTop.coe_le_coe.mp (hUs ▸ hDr ▸ (h i).1)
          have hrv : r≤v := by exact WithTop.coe_le_coe.mp (hDr ▸ hv ▸ (h i).2)
          have h1 := (ih s hUs).trans (hL hsr)
          have h2 := hR hrv
          have h3 := hu (i+1) v hv
          have h4 := hd i r hDr
          push_cast
          linarith
  have K (i : ℕ) (r : ℝ≥0) (hr : D i=(r:WithTop ℝ≥0)) : ((i:ℝ)+1)*ε≤R r := by
    have hu' : U i ≠ ⊤ := by
      intro hT
      have hK := (h i).1
      rw [hT,hr] at hK
      exact (WithTop.coe_lt_top r).not_ge hK
    cases hs : U i with
    | top => exact (hu' hs).elim
    | coe s =>
      have hsr : s≤r := by exact WithTop.coe_le_coe.mp (hs ▸ hr ▸ (h i).1)
      have h := (H i s hs).trans (hL hsr)
      linarith [hd i r hr]
  have finish (T : ℕ → WithTop ℝ≥0) (hT : Monotone T) (A : ℝ≥0 → ℝ)
      (hA : Monotone A) (ha0 : 0≤A 0)
      (hh : ∀ (i : ℕ) (s : ℝ≥0), T i=(s:WithTop ℝ≥0) → ((i:ℝ)+1)*ε≤A s)
      (t : ℝ≥0) (ht : ∃ n, (t:WithTop ℝ≥0)<T n) :
      (∑' i, if T i≤(t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ≤ ENNReal.ofReal (A t/ε) := by
    obtain ⟨k,hk,_,he⟩ := Noba2021.Bridges.countOfMonotoneClockPrefix T hT t ht
    rw [he]
    cases k with
    | zero => simp
    | succ i =>
      have hle := hk i (Nat.lt_succ_self _)
      cases hI : T i with
      | top => exact False.elim ((WithTop.coe_lt_top t).not_ge (hI ▸ hle))
      | coe s =>
        have hs : s≤t := WithTop.coe_le_coe.mp (hI ▸ hle)
        have hA' := (hh i s hI).trans (hA hs)
        have hdiv : ((i+1:ℕ):ℝ)≤A t/ε := (le_div_iff₀ hε).mpr (by exact_mod_cast hA')
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hdiv
  intro t
  obtain ⟨n,hn⟩ := hf t
  exact ⟨finish U hU L hL hL0 H t ⟨n,hn⟩,
    finish D hD R hR hR0 K t ⟨n,hn.trans_le (h n).1⟩⟩
