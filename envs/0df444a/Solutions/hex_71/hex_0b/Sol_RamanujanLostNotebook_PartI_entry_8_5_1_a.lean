-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_8_5_1_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:56:54.464906+00:00
-- url     : https://prove2.me/submissions/d717453f-6b15-468f-a63d-47ba5e5aaa1f

import Definitions.hex_55.hex_b7.Def_RamanujanLostNotebook_PartI_ch08_ch08CF
import Definitions.hex_7f.hex_90.Def_RNotes_PartI_Chapter08_Entry_8_5_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_8_5_1_a`

Title: Tail recurrence of the continued fraction u_lambda.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Entry 8.5.1, p. 214, eq. (8.5.2).
Follows from: `RNotes.PartI.Chapter08.Entry_8_5_1_Proof.entry_8_5_1_part01` (proves the statement def `RNotes.PartI.Chapter08.Entry_8_5_1.part01LiteralStatement lambda x`). It is a conditional identity: for x > 0 it assumes that both backward approximant sequences `1 / tail lambda x n 0` and `1 / tail (lambda - 1) x n 0` converge and that `u (lambda - 1) x ≠ 0`, and then derives u lambda x + 1 / u (lambda - 1) x = 1 + e^(lambda x). The imported module
`RNotes.PartI.Chapter08.Entry_8_5_1` holds only the statement; import `RNotes.PartI.Chapter08.Entry_8_5_1_Proof`.
Difference: the node asserts, for x near 0 on the right, the existence of the limits u, v, that v ≠ 0, and that both continuant denominators are eventually nonzero; rnote assumes convergence and v ≠ 0 and proves none of these. Only the final algebraic step (the recurrence from the limits) follows from rnote; the convergence for small x > 0 is not proved in rnote.
Difference: the node uses forward continuants `ch08CF` with complex coercions of the real terms 1 + e^((lambda + k) x); rnote uses real backward tails `tail lambda x n 0` (tail at depth n begins with 1 + e^((lambda + 1) x)) and `u = limUnder`. The match of ch08CF quotients with 1 / tail lambda x (N-1) 0, eventual nonvanishing of the continuant denominators, and the real-to-complex coercion are unchecked.
Difference: rnote is stated for each fixed x > 0; the node is an eventually-in-x statement for x tending to 0 from the right, for fixed lambda.
-/
namespace RamanujanLostNotebook.PartI

open Filter Topology

private noncomputable def entry851B (l x : ℝ) (n : ℕ) : ℝ :=
  1 + Real.exp ((l + (n : ℝ)) * x)

/-- Real continuant with arbitrary initial functions. -/
private noncomputable def entry851R (l : ℝ) (a b : ℝ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => a x
  | 1 => b x
  | n + 2 => entry851B l x (n + 2) * entry851R l a b x (n + 1) -
      entry851R l a b x n

private noncomputable def entry851P (l x : ℝ) (n : ℕ) : ℝ :=
  entry851R l (fun _ => 0) (fun _ => 1) x n

private noncomputable def entry851D (l x : ℝ) (n : ℕ) : ℝ :=
  entry851R l (fun _ => 1) (fun y => entry851B l y 1) x n

private noncomputable def entry851E (l x : ℝ) (n : ℕ) : ℝ :=
  2 * entry851D l x n - entry851P l x n

private theorem entry851P_step (l x : ℝ) (n : ℕ) :
    entry851P l x (n + 2) = entry851B l x (n + 2) *
      entry851P l x (n + 1) - entry851P l x n := rfl

private theorem entry851D_step (l x : ℝ) (n : ℕ) :
    entry851D l x (n + 2) = entry851B l x (n + 2) *
      entry851D l x (n + 1) - entry851D l x n := rfl

private theorem entry851E_step (l x : ℝ) (n : ℕ) :
    entry851E l x (n + 2) = entry851B l x (n + 2) *
      entry851E l x (n + 1) - entry851E l x n := by
  unfold entry851E
  rw [entry851P_step l x n, entry851D_step l x n]
  ring

private theorem entry851B_cont (l : ℝ) (n : ℕ) :
    Continuous (fun x : ℝ => entry851B l x n) := by
  unfold entry851B
  fun_prop

private theorem entry851R_cont (l : ℝ) (a b : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) (n : ℕ) :
    Continuous (fun x => entry851R l a b x n) := by
  have h : ∀ k : ℕ, Continuous (fun x => entry851R l a b x k) ∧
      Continuous (fun x => entry851R l a b x (k + 1)) := by
    intro k
    induction k with
    | zero => exact ⟨ha, hb⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change Continuous (fun x => entry851B l x (k + 2) *
        entry851R l a b x (k + 1) - entry851R l a b x k)
      exact ((entry851B_cont l (k + 2)).mul ih.2).sub ih.1
  exact (h n).1

private theorem entry851R_at_zero (l : ℝ) (a b : ℝ → ℝ) (n : ℕ) :
    entry851R l a b 0 n = a 0 + (n : ℝ) * (b 0 - a 0) := by
  have hb0 (k : ℕ) : entry851B l 0 k = 2 := by
    norm_num [entry851B]
  have h : ∀ k : ℕ,
      entry851R l a b 0 k = a 0 + (k : ℝ) * (b 0 - a 0) ∧
      entry851R l a b 0 (k + 1) = a 0 + ((k + 1 : ℕ) : ℝ) * (b 0 - a 0) := by
    intro k
    induction k with
    | zero =>
      constructor <;> simp [entry851R] <;> ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change entry851B l 0 (k + 2) * entry851R l a b 0 (k + 1) -
        entry851R l a b 0 k =
          a 0 + ((k + 2 : ℕ) : ℝ) * (b 0 - a 0)
      rw [hb0, ih.1, ih.2]
      push_cast
      ring
  exact (h n).1

private theorem entry851P_cont (l : ℝ) (n : ℕ) :
    Continuous (fun x => entry851P l x n) :=
  entry851R_cont l _ _ continuous_const continuous_const n

private theorem entry851D_cont (l : ℝ) (n : ℕ) :
    Continuous (fun x => entry851D l x n) :=
  entry851R_cont l _ _ continuous_const (entry851B_cont l 1) n

private theorem entry851P_zero (l : ℝ) (n : ℕ) :
    entry851P l 0 n = (n : ℝ) := by
  unfold entry851P
  rw [entry851R_at_zero]
  simp

private theorem entry851D_zero (l : ℝ) (n : ℕ) :
    entry851D l 0 n = (n : ℝ) + 1 := by
  unfold entry851D
  rw [entry851R_at_zero]
  norm_num [entry851B] <;> ring

private theorem entry851E_zero (l : ℝ) (n : ℕ) :
    entry851E l 0 n = (n : ℝ) + 2 := by
  unfold entry851E
  rw [entry851D_zero, entry851P_zero]
  ring

/-- Finitely many strict inequalities persist in a neighbourhood of zero. -/
private theorem entry851_prefix (f : ℝ → ℕ → ℝ)
    (hc : ∀ n, Continuous (fun x => f x n))
    (h0 : ∀ n, 0 < f 0 n ∧ f 0 n < f 0 (n + 1)) (M : ℕ) :
    ∀ᶠ x : ℝ in nhds 0, ∀ n : ℕ, n ≤ M → 0 < f x n ∧ f x n < f x (n + 1) := by
  have he (n : ℕ) : ∀ᶠ x : ℝ in nhds 0, 0 < f x n ∧ f x n < f x (n + 1) := by
    have hn : Tendsto (fun x => f x n) (nhds 0) (nhds (f 0 n)) :=
      (hc n).continuousAt
    have hn1 : Tendsto (fun x => f x (n + 1)) (nhds 0) (nhds (f 0 (n + 1))) :=
      (hc (n + 1)).continuousAt
    exact (hn.eventually (eventually_gt_nhds (h0 n).1)).and
      (hn.eventually_lt hn1 (h0 n).2)
  induction M with
  | zero =>
    filter_upwards [he 0] with x hx
    intro n hn
    have h : n = 0 := by omega
    subst n
    exact hx
  | succ M ih =>
    filter_upwards [ih, he (M + 1)] with x hx hy
    intro n hn
    by_cases h : n ≤ M
    · exact hx n h
    · have hh : n = M + 1 := by omega
      subst n
      exact hy

/-- Once coefficients are at least 2, a positive increasing pair stays
positive and increasing under the recurrence. -/
private theorem entry851_growth (l x : ℝ) (f : ℕ → ℝ) (M : ℕ)
    (hrec : ∀ n, f (n + 2) = entry851B l x (n + 2) * f (n + 1) - f n)
    (hb : ∀ n : ℕ, M ≤ n → 2 ≤ entry851B l x (n + 2))
    (hp : ∀ n : ℕ, n ≤ M → 0 < f n ∧ f n < f (n + 1)) :
    ∀ n : ℕ, 0 < f n ∧ f n < f (n + 1) := by
  intro n
  induction n with
  | zero => exact hp 0 (Nat.zero_le M)
  | succ n ih =>
    by_cases hn : n + 1 ≤ M
    · exact hp (n + 1) hn
    · have hpos : 0 < f (n + 1) := lt_trans ih.1 ih.2
      have hc : 2 ≤ entry851B l x (n + 2) := hb n (by omega)
      have hm := mul_nonneg (sub_nonneg.mpr hc) hpos.le
      refine ⟨hpos, ?_⟩
      change f (n + 1) < f (n + 2)
      rw [hrec n]
      nlinarith only [hm, ih.2]

private theorem entry851_det (l x : ℝ) (n : ℕ) :
    entry851P l x (n + 1) * entry851D l x n -
      entry851P l x n * entry851D l x (n + 1) = 1 := by
  induction n with
  | zero => simp [entry851P, entry851D, entry851R]
  | succ n ih =>
    change entry851P l x (n + 2) * entry851D l x (n + 1) -
      entry851P l x (n + 1) * entry851D l x (n + 2) = 1
    rw [entry851P_step, entry851D_step]
    linear_combination ih

/-- For fixed l and sufficiently small positive x, all real denominators
are positive and the real forward quotients have a finite limit. -/
private theorem entry851_convergence (l : ℝ) :
    ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (∀ n : ℕ, 0 < entry851D l x n) ∧
      ∃ u : ℝ, Tendsto (fun n => entry851P l x n / entry851D l x n) atTop (nhds u) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (-l)
  have hD0 (n : ℕ) : 0 < entry851D l 0 n ∧ entry851D l 0 n < entry851D l 0 (n + 1) := by
    rw [entry851D_zero, entry851D_zero]
    push_cast
    constructor <;> (first | positivity | linarith)
  have hE0 (n : ℕ) : 0 < entry851E l 0 n ∧ entry851E l 0 n < entry851E l 0 (n + 1) := by
    rw [entry851E_zero, entry851E_zero]
    push_cast
    constructor <;> (first | positivity | linarith)
  have hD := entry851_prefix (entry851D l) (entry851D_cont l) hD0 M
  have hEcont (n : ℕ) : Continuous (fun x => entry851E l x n) := by
    unfold entry851E
    have hc : Continuous (fun _ : ℝ => (2 : ℝ)) := continuous_const
    exact (hc.mul (entry851D_cont l n)).sub (entry851P_cont l n)
  have hE := entry851_prefix (entry851E l) hEcont hE0 M
  have hxpos : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), x ∈ Set.Ioi (0 : ℝ) :=
    self_mem_nhdsWithin
  filter_upwards [hD.filter_mono nhdsWithin_le_nhds,
    hE.filter_mono nhdsWithin_le_nhds, hxpos] with x hxD hxE hx
  have hx0 : 0 < x := hx
  have hb (n : ℕ) (hn : M ≤ n) : 2 ≤ entry851B l x (n + 2) := by
    have hn' : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hp : 0 ≤ (l + ((n + 2 : ℕ) : ℝ)) * x := by
      apply mul_nonneg _ hx0.le
      push_cast
      linarith
    have he : 1 ≤ Real.exp ((l + ((n + 2 : ℕ) : ℝ)) * x) := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hp
    unfold entry851B
    linarith
  have hd := entry851_growth l x (entry851D l x) M (entry851D_step l x) hb hxD
  have he := entry851_growth l x (entry851E l x) M (entry851E_step l x) hb hxE
  refine ⟨fun n => (hd n).1, ?_⟩
  let r : ℕ → ℝ := fun n => entry851P l x n / entry851D l x n
  have hm : Monotone r := by
    apply monotone_nat_of_le_succ
    intro n
    dsimp only [r]
    apply (div_le_div_iff₀ (hd n).1 (hd (n + 1)).1).2
    linarith only [entry851_det l x n]
  have hbound : BddAbove (Set.range r) := by
    refine ⟨2, ?_⟩
    rintro y ⟨n, rfl⟩
    change entry851P l x n / entry851D l x n ≤ 2
    apply (div_le_iff₀ (hd n).1).2
    have h := (he n).1
    unfold entry851E at h
    linarith
  exact ⟨_, tendsto_atTop_ciSup hm hbound⟩

private theorem entry851_bshift (l x : ℝ) (n : ℕ) :
    entry851B (l - 1) x (n + 1) = entry851B l x n := by
  unfold entry851B
  rw [show (l - 1 + ((n + 1 : ℕ) : ℝ)) * x =
      (l + (n : ℝ)) * x by push_cast; ring]

/-- Exact first-column shift, before taking quotients. -/
private theorem entry851_shift (l x : ℝ) (n : ℕ) :
    entry851P (l - 1) x (n + 1) = entry851D l x n ∧
    entry851D (l - 1) x (n + 1) =
      entry851B (l - 1) x 1 * entry851D l x n - entry851P l x n := by
  let rel : ℕ → Prop := fun k =>
    entry851P (l - 1) x (k + 1) = entry851D l x k ∧
    entry851D (l - 1) x (k + 1) =
      entry851B (l - 1) x 1 * entry851D l x k - entry851P l x k
  have h : ∀ k : ℕ, rel k ∧ rel (k + 1) := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp [rel, entry851P, entry851D, entry851R]
      · dsimp only [rel]
        change (entry851B (l - 1) x 2 * 1 - 0 = entry851B l x 1) ∧
          (entry851B (l - 1) x 2 * entry851B (l - 1) x 1 - 1 =
            entry851B (l - 1) x 1 * entry851B l x 1 - 1)
        rw [entry851_bshift l x 1]
        constructor <;> ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h0 := ih.1
      have h1 := ih.2
      dsimp only [rel] at h0 h1
      change rel (k + 2)
      dsimp only [rel]
      rw [entry851P_step (l - 1) x (k + 1), entry851D_step (l - 1) x (k + 1),
        entry851_bshift l x (k + 2), h0.1, h1.1, h0.2, h1.2,
        entry851D_step l x k, entry851P_step l x k]
      constructor <;> ring
  exact (h n).1

private theorem entry851_pair (l x : ℝ) (n : ℕ) :
    ch08CF (fun k : ℕ => if k = 1 then (1 : ℂ) else -1)
      (fun k : ℕ => 1 + ((Real.exp ((l + k) * x) : ℝ) : ℂ)) 0 n =
      ((entry851P l x n : ℂ), (entry851D l x n : ℂ)) := by
  let a : ℕ → ℂ := fun k => if k = 1 then 1 else -1
  let b : ℕ → ℂ := fun k => 1 + ((Real.exp ((l + k) * x) : ℝ) : ℂ)
  let c : ℕ → ℂ × ℂ := ch08CF a b 0
  have hb (k : ℕ) : b k = (entry851B l x k : ℂ) := by
    simp [b, entry851B]
  have h : ∀ k : ℕ, c k = ((entry851P l x k : ℂ), (entry851D l x k : ℂ)) ∧
      c (k + 1) = ((entry851P l x (k + 1) : ℂ), (entry851D l x (k + 1) : ℂ)) := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp [c, ch08CF, entry851P, entry851D, entry851R]
      · change (b 1 * 0 + a 1, b 1) = ((1 : ℂ), (entry851B l x 1 : ℂ))
        rw [hb 1]
        simp [a]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change (b (k + 2) * (c (k + 1)).1 + a (k + 2) * (c k).1,
          b (k + 2) * (c (k + 1)).2 + a (k + 2) * (c k).2) =
        ((entry851P l x (k + 2) : ℂ), (entry851D l x (k + 2) : ℂ))
      have ha : a (k + 2) = -1 := if_neg (by omega)
      rw [hb, ha, ih.1, ih.2, entry851P_step, entry851D_step]
      simp [sub_eq_add_neg]
  exact (h n).1

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter Topology
theorem solution (lambda : ℝ) :
    ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∃ u v : ℝ,
        (∀ᶠ N : ℕ in Filter.atTop,
          (ch08CF (fun k : ℕ => if k = 1 then (1 : ℂ) else -1)
            (fun k : ℕ => 1 + ((Real.exp ((lambda + k) * x) : ℝ) : ℂ)) 0 N).2 ≠ 0 ∧
          (ch08CF (fun k : ℕ => if k = 1 then (1 : ℂ) else -1)
            (fun k : ℕ => 1 + ((Real.exp ((lambda - 1 + k) * x) : ℝ) : ℂ)) 0 N).2 ≠ 0) ∧
        Filter.Tendsto (fun N : ℕ =>
          let c := ch08CF (fun k : ℕ => if k = 1 then (1 : ℂ) else -1)
            (fun k : ℕ => 1 + ((Real.exp ((lambda + k) * x) : ℝ) : ℂ)) 0 N
          c.1 / c.2) Filter.atTop (nhds (u : ℂ)) ∧
        Filter.Tendsto (fun N : ℕ =>
          let c := ch08CF (fun k : ℕ => if k = 1 then (1 : ℂ) else -1)
            (fun k : ℕ => 1 + ((Real.exp ((lambda - 1 + k) * x) : ℝ) : ℂ)) 0 N
          c.1 / c.2) Filter.atTop (nhds (v : ℂ)) ∧
        v ≠ 0 ∧ u + 1 / v = 1 + Real.exp (lambda * x) := by
  filter_upwards [entry851_convergence lambda, entry851_convergence (lambda - 1)]
    with x hx hy
  obtain ⟨hd, u, hu⟩ := hx
  obtain ⟨he, v, hv⟩ := hy
  let b : ℝ := entry851B (lambda - 1) x 1
  let r : ℕ → ℝ := fun n => entry851P lambda x n / entry851D lambda x n
  let s : ℕ → ℝ := fun n => entry851P (lambda - 1) x n / entry851D (lambda - 1) x n
  have hfinite (n : ℕ) : (b - r n) * s (n + 1) = 1 := by
    have h := entry851_shift lambda x n
    dsimp only [r, s, b]
    have hn := ne_of_gt (hd n)
    have hn' := ne_of_gt (he (n + 1))
    have hquot :
        entry851B (lambda - 1) x 1 - entry851P lambda x n / entry851D lambda x n =
          entry851D (lambda - 1) x (n + 1) / entry851D lambda x n := by
      apply (eq_div_iff hn).2
      rw [sub_mul, div_mul_cancel₀ _ hn, h.2]
    rw [hquot, h.1]
    field_simp [hn, hn']
  have ht : Tendsto (fun n => (b - r n) * s (n + 1)) atTop (nhds ((b - u) * v)) :=
    ((tendsto_const_nhds (x := b)).sub hu).mul (hv.comp (tendsto_add_atTop_nat 1))
  have ht1 : Tendsto (fun n => (b - r n) * s (n + 1)) atTop (nhds 1) := by
    exact (tendsto_const_nhds (x := (1 : ℝ))).congr'
      (Eventually.of_forall fun n => (hfinite n).symm)
  have hid : (b - u) * v = 1 := tendsto_nhds_unique ht ht1
  have hv0 : v ≠ 0 := by
    intro hz
    simp [hz] at hid
  have hrec : b - u = 1 / v := (eq_div_iff hv0).2 hid
  have hb : b = 1 + Real.exp (lambda * x) := by
    dsimp only [b]
    rw [entry851_bshift lambda x 0]
    simp [entry851B]
  refine ⟨u, v, ?_, ?_, ?_, hv0, ?_⟩
  · apply Eventually.of_forall
    intro n
    rw [entry851_pair lambda x n, entry851_pair (lambda - 1) x n]
    constructor
    · change (entry851D lambda x n : ℂ) ≠ 0
      exact_mod_cast (ne_of_gt (hd n))
    · change (entry851D (lambda - 1) x n : ℂ) ≠ 0
      exact_mod_cast (ne_of_gt (he n))
  · have huc := hu.ofReal
    refine huc.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [entry851_pair lambda x n]
    simp
  · have hvc := hv.ofReal
    refine hvc.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [entry851_pair (lambda - 1) x n]
    simp
  · linarith only [hrec, hb]
