-- Prove2me | solution 1 for OpenAddr.yao_false
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-12T01:54:34.754577+00:00
-- url     : https://prove2.me/submissions/6125a77c-7786-47c3-8bc8-afdaf4083627

import Mathlib
import Definitions.hex_a1.hex_cb.Def_OpenAddr
set_option autoImplicit false

section
set_option autoImplicit false

open Finset

namespace OpenAddr
namespace WCLB

variable {n H : ℕ}

/-- Expectation over `k` further i.i.d. probe sequences. -/
noncomputable def ev (P : PMF (Seq n H)) : ℕ → (List (Seq n H) → ℝ) → List (Seq n H) → ℝ
  | 0, f, l => f l
  | k + 1, f, l => ∑ h, (P h).toReal * ev P k f (l ++ [h])

/-- All sequences of the list lie in the support. -/
def Supp (P : PMF (Seq n H)) (l : List (Seq n H)) : Prop := ∀ g ∈ l, P g ≠ 0

variable (P : PMF (Seq n H))

lemma p_nonneg (h : Seq n H) : 0 ≤ (P h).toReal := ENNReal.toReal_nonneg

lemma sum_p : ∑ h, (P h).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top P a)]
  have h1 : ∑ a, P a = 1 := by rw [← tsum_fintype (L := SummationFilter.unconditional _)]; exact PMF.tsum_coe P
  rw [h1]; simp

lemma ev_zero (f : List (Seq n H) → ℝ) (l : List (Seq n H)) : ev P 0 f l = f l := rfl

lemma ev_succ (k : ℕ) (f : List (Seq n H) → ℝ) (l : List (Seq n H)) :
    ev P (k + 1) f l = ∑ h, (P h).toReal * ev P k f (l ++ [h]) := rfl

lemma ev_const (k : ℕ) (c : ℝ) (l : List (Seq n H)) : ev P k (fun _ => c) l = c := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => rw [ev_succ]; simp only [ih]; rw [← Finset.sum_mul, sum_p, one_mul]

lemma ev_add (k : ℕ) (f g : List (Seq n H) → ℝ) (l : List (Seq n H)) :
    ev P k (fun x => f x + g x) l = ev P k f l + ev P k g l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => simp only [ev_succ, ih, mul_add, Finset.sum_add_distrib]

lemma ev_smul (k : ℕ) (c : ℝ) (f : List (Seq n H) → ℝ) (l : List (Seq n H)) :
    ev P k (fun x => c * f x) l = c * ev P k f l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    simp only [ev_succ, ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring

lemma ev_sub (k : ℕ) (f g : List (Seq n H) → ℝ) (l : List (Seq n H)) :
    ev P k (fun x => f x - g x) l = ev P k f l - ev P k g l := by
  have h1 := ev_add P k f (fun x => (-1) * g x) l
  rw [ev_smul] at h1
  have : (fun x => f x + -1 * g x) = (fun x => f x - g x) := by funext x; ring
  rw [this] at h1; rw [h1]; ring

lemma ev_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → List (Seq n H) → ℝ)
    (l : List (Seq n H)) :
    ev P k (fun x => ∑ i ∈ s, f i x) l = ∑ i ∈ s, ev P k (f i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [ev_add, ih]

lemma ev_mono_supp (k : ℕ) (f g : List (Seq n H) → ℝ) (l : List (Seq n H))
    (hfg : ∀ e : List (Seq n H), e.length = k → Supp P e → f (l ++ e) ≤ g (l ++ e)) :
    ev P k f l ≤ ev P k g l := by
  induction k generalizing l with
  | zero =>
    have := hfg [] rfl (by intro g hg; simp at hg)
    simpa [ev_zero] using this
  | succ k ih =>
    rw [ev_succ, ev_succ]
    refine Finset.sum_le_sum fun h _ => ?_
    by_cases hP : P h = 0
    · simp [hP]
    · refine mul_le_mul_of_nonneg_left ?_ (p_nonneg P h)
      refine ih (l ++ [h]) fun e he hs => ?_
      have := hfg (h :: e) (by simp [he]) (by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hP
        · exact hs g hg)
      simpa using this

lemma ev_mono (k : ℕ) (f g : List (Seq n H) → ℝ) (l : List (Seq n H))
    (hfg : ∀ x, f x ≤ g x) : ev P k f l ≤ ev P k g l :=
  ev_mono_supp P k f g l fun _ _ _ => hfg _

lemma ev_comp (j k : ℕ) (f : List (Seq n H) → ℝ) (l : List (Seq n H)) :
    ev P (j + k) f l = ev P j (ev P k f) l := by
  induction j generalizing l with
  | zero => simp [ev_zero]
  | succ j ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega, ev_succ, ev_succ]
    simp only [ih]

lemma ev_succ' (k : ℕ) (f : List (Seq n H) → ℝ) (l : List (Seq n H)) :
    ev P (k + 1) f l = ev P k (fun x => ∑ h, (P h).toReal * f (x ++ [h])) l := by
  rw [ev_comp]; rfl

lemma exists_supp (k : ℕ) (G : List (Seq n H) → ℝ) (l : List (Seq n H)) (x : ℝ)
    (hx : x ≤ ev P k G l) :
    ∃ e : List (Seq n H), e.length = k ∧ Supp P e ∧ x ≤ G (l ++ e) := by
  induction k generalizing l with
  | zero => exact ⟨[], rfl, by intro g hg; simp at hg, by simpa [ev_zero] using hx⟩
  | succ k ih =>
    rw [ev_succ] at hx
    have : ∃ h, P h ≠ 0 ∧ x ≤ ev P k G (l ++ [h]) := by
      by_contra hne
      push Not at hne
      have hex : ∃ h, P h ≠ 0 := by
        by_contra h0
        push Not at h0
        have := sum_p P
        simp [h0] at this
      obtain ⟨h0, hh0⟩ := hex
      have hlt : ∑ h, (P h).toReal * ev P k G (l ++ [h]) < ∑ h, (P h).toReal * x := by
        refine Finset.sum_lt_sum (fun h _ => ?_) ⟨h0, Finset.mem_univ _, ?_⟩
        · by_cases hP : P h = 0
          · simp [hP]
          · exact mul_le_mul_of_nonneg_left (hne h hP).le (p_nonneg P h)
        · refine mul_lt_mul_of_pos_left (hne h0 hh0) ?_
          exact ENNReal.toReal_pos hh0 (PMF.apply_ne_top P h0)
      rw [← Finset.sum_mul, sum_p, one_mul] at hlt
      linarith
    obtain ⟨h, hP, hh⟩ := this
    obtain ⟨e, he, hs, hxe⟩ := ih (l ++ [h]) hh
    refine ⟨h :: e, by simp [he], ?_, by simpa using hxe⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hP
    · exact hs g hg

/-- Sums over `Fin k`-indexed i.i.d. families are `ev`. -/
lemma sum_fin_eq_ev (k : ℕ) (f : List (Seq n H) → ℝ) (l : List (Seq n H)) :
    ∑ hs : Fin k → Seq n H, (∏ i, (P (hs i)).toReal) * f (l ++ List.ofFn hs) = ev P k f l := by
  induction k generalizing l with
  | zero => simp [ev_zero]
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ => Seq n H).sum_comp, Fintype.sum_prod_type, ev_succ]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← ih (l ++ [h]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun tl _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, List.append_assoc, List.singleton_append]
    ring

end WCLB
end OpenAddr

end

section
set_option autoImplicit false
open Finset
namespace OpenAddr
namespace WCLB
variable {n H : ℕ} (S : Scheme n H)

lemma occupied_concat (l : List (Seq n H)) (h : Seq n H) :
    S.occupied (l ++ [h]) = insert (S.slot l h) (S.occupied l) := by
  ext x
  simp only [Scheme.occupied, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, Finset.mem_range, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · right
      refine ⟨i, hi, ?_⟩
      rw [List.take_append_of_le_length hi.le, List.getElem_append_left hi]
    · left
      simp
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨l.length, by omega, by simp⟩
    · refine ⟨i, by omega, ?_⟩
      rw [List.take_append_of_le_length hi.le, List.getElem_append_left hi]

lemma occupied_nil : S.occupied [] = ∅ := by
  simp [Scheme.occupied]

lemma occupied_mono (l e : List (Seq n H)) : S.occupied l ⊆ S.occupied (l ++ e) := by
  induction e generalizing l with
  | nil => simp
  | cons h e ih =>
    have := ih (l ++ [h])
    rw [List.append_assoc, List.singleton_append] at this
    refine Finset.Subset.trans ?_ this
    rw [occupied_concat]
    exact Finset.subset_insert _ _

lemma card_occupied (m : ℕ) (hv : S.Valid m) (l : List (Seq n H)) (hs : Supp S.P l)
    (hl : l.length ≤ m) : (S.occupied l).card = l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [occupied_nil]
  | append_singleton l h ih =>
    have hsl : Supp S.P l := fun g hg => hs g (List.mem_append_left _ hg)
    have hh : S.P h ≠ 0 := hs h (by simp)
    simp only [List.length_append, List.length_singleton] at hl ⊢
    rw [occupied_concat, Finset.card_insert_of_notMem (hv l (by omega) hsl h hh), ih hsl (by omega)]

/-- Value of a function at the last element of a list. -/
noncomputable def onLast (g : List (Seq n H) → Seq n H → ℝ) (l : List (Seq n H)) : ℝ :=
  match l.getLast? with
  | none => 0
  | some h => g l.dropLast h

lemma onLast_concat (g : List (Seq n H) → Seq n H → ℝ) (l : List (Seq n H)) (h : Seq n H) :
    onLast g (l ++ [h]) = g l h := by
  simp [onLast]

lemma expY_eq (t : ℕ) :
    S.expY t = ev S.P t (fun l => ∑ h, (S.P h).toReal * (((S.A l h : ℕ) : ℝ) + 1)) [] := by
  have key := sum_fin_eq_ev S.P (t + 1)
    (onLast fun l h => (((S.A l h : ℕ) : ℝ) + 1)) []
  rw [ev_succ'] at key
  simp only [onLast_concat, List.nil_append] at key
  rw [← key, Scheme.expY]
  refine Finset.sum_congr rfl fun hs _ => ?_
  congr 1
  rw [List.ofFn_succ', List.concat_eq_append, onLast_concat]
  push_cast; rfl

/-! ### The argument for a fixed bound `c` -/

variable (c : ℝ)

/-- Indicator that the key with probe sequence `h` after `pre` is fast. -/
noncomputable def fastg (pre : List (Seq n H)) (h : Seq n H) : ℝ :=
  if (((S.A pre h : ℕ) : ℝ) + 1 ≤ 2 * c) then 1 else 0

/-- The fast probes of `h`. -/
noncomputable def F (h : Seq n H) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin H => ((i : ℕ) : ℝ) + 1 ≤ 2 * c).image h

lemma card_F_le (hc : 0 ≤ c) (h : Seq n H) : ((F c h).card : ℝ) ≤ 2 * c := by
  have h1 : (F c h).card ≤ ⌊2 * c⌋₊ := by
    refine (Finset.card_image_le).trans ?_
    have : (Finset.univ.filter fun i : Fin H => ((i : ℕ) : ℝ) + 1 ≤ 2 * c).card ≤
        (Finset.range ⌊2 * c⌋₊).card := by
      refine Finset.card_le_card_of_injOn (fun i => (i : ℕ)) ?_ ?_
      · intro i hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
        simp only [Finset.coe_range, Set.mem_Iio]
        have : ((i : ℕ) + 1 : ℕ) ≤ ⌊2 * c⌋₊ := Nat.le_floor (by push_cast; exact hi)
        omega
      · intro i _ j _ hij
        exact Fin.ext hij
    simpa using this
  calc ((F c h).card : ℝ) ≤ (⌊2 * c⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ 2 * c := Nat.floor_le (by linarith)

lemma markov (t : ℕ) (hc : 0 < c) (hY : S.expY t ≤ c) :
    1 / 2 ≤ ev S.P t (fun l => ∑ h, (S.P h).toReal * fastg S c l h) [] := by
  rw [expY_eq] at hY
  have hpt : ∀ l : List (Seq n H),
      1 + (-(1 / (2 * c))) * (∑ h, (S.P h).toReal * (((S.A l h : ℕ) : ℝ) + 1)) ≤
        ∑ h, (S.P h).toReal * fastg S c l h := by
    intro l
    have : 1 + (-(1 / (2 * c))) * (∑ h, (S.P h).toReal * (((S.A l h : ℕ) : ℝ) + 1)) =
        ∑ h, (S.P h).toReal * (1 - (((S.A l h : ℕ) : ℝ) + 1) / (2 * c)) := by
      have e1 : ∑ h, (S.P h).toReal * (1 - (((S.A l h : ℕ) : ℝ) + 1) / (2 * c)) =
          ∑ h, (S.P h).toReal * 1 +
            ∑ h, (-(1 / (2 * c))) * ((S.P h).toReal * (((S.A l h : ℕ) : ℝ) + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        ring
      rw [e1, ← Finset.mul_sum]
      simp only [mul_one, sum_p]
    rw [this]
    refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (p_nonneg _ _)
    unfold fastg
    split_ifs with hf
    · have : 0 ≤ (((S.A l h : ℕ) : ℝ) + 1) / (2 * c) := by positivity
      linarith
    · push Not at hf
      have : 1 < (((S.A l h : ℕ) : ℝ) + 1) / (2 * c) := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      linarith
  have := ev_mono S.P t _ _ [] hpt
  rw [ev_add, ev_const, ev_smul] at this
  have h2 : (1 / (2 * c)) * ev S.P t (fun l => ∑ h, (S.P h).toReal * (((S.A l h : ℕ) : ℝ) + 1)) [] ≤
      1 / 2 := by
    calc _ ≤ (1 / (2 * c)) * c := mul_le_mul_of_nonneg_left hY (by positivity)
      _ = 1 / 2 := by field_simp
  linarith

/-- The per-scale inequality: after a support prefix `hp`, the fast insertions land in
`v ∪ t`; those in `t` are at most `|t|`, those in `v` cost probability `q`. -/
lemma core (m : ℕ) (hv : S.Valid m) (hp : List (Seq n H)) (hs : Supp S.P hp)
    (t v : Finset (Fin n)) (hcov : ∀ x, x ∉ S.occupied hp → x ∉ t → x ∈ v) (M : ℕ)
    (hM : hp.length + M ≤ m) :
    ∑ k ∈ Finset.range M, ev S.P k (fun l => ∑ h, (S.P h).toReal * fastg S c l h) hp ≤
      M * (∑ h, (S.P h).toReal * (if (F c h ∩ v).Nonempty then 1 else 0)) + t.card := by
  classical
  set q := ∑ h, (S.P h).toReal * (if (F c h ∩ v).Nonempty then (1 : ℝ) else 0) with hq
  set Φ : List (Seq n H) → ℝ := fun l => ((t ∩ S.occupied l).card : ℝ) with hΦ
  have step : ∀ k ∈ Finset.range M,
      ev S.P k (fun l => ∑ h, (S.P h).toReal * fastg S c l h) hp ≤
        q + (ev S.P (k + 1) Φ hp - ev S.P k Φ hp) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [ev_succ']
    have hrhs : q + (ev S.P k (fun x => ∑ h, (S.P h).toReal * Φ (x ++ [h])) hp - ev S.P k Φ hp) =
        ev S.P k (fun x => q + (∑ h, (S.P h).toReal * Φ (x ++ [h]) - Φ x)) hp := by
      rw [ev_add, ev_const, ev_sub]
    rw [hrhs]
    refine ev_mono_supp S.P k _ _ hp fun e he hse => ?_
    set x := hp ++ e
    have hsx : Supp S.P x := by
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact hs g hg
      · exact hse g hg
    have hxl : x.length < m := by simp [x, he]; omega
    have : q + (∑ h, (S.P h).toReal * Φ (x ++ [h]) - Φ x) =
        ∑ h, (S.P h).toReal * ((if (F c h ∩ v).Nonempty then (1 : ℝ) else 0) +
          (Φ (x ++ [h]) - Φ x)) := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hq]
      rw [← Finset.sum_mul, sum_p, one_mul]
    rw [this]
    refine Finset.sum_le_sum fun h _ => ?_
    by_cases hP : S.P h = 0
    · simp [hP]
    refine mul_le_mul_of_nonneg_left ?_ (p_nonneg _ _)
    have hnot : S.slot x h ∉ S.occupied x := hv x hxl hsx h hP
    have hnot' : S.slot x h ∉ S.occupied hp := fun hm => hnot (occupied_mono S hp e hm)
    have hΦx : Φ (x ++ [h]) - Φ x = if S.slot x h ∈ t then 1 else 0 := by
      simp only [hΦ, occupied_concat]
      split_ifs with ht
      · rw [Finset.inter_insert_of_mem ht, Finset.card_insert_of_notMem
          (fun hm => hnot (Finset.mem_inter.mp hm).2)]
        push_cast; ring
      · rw [Finset.inter_insert_of_notMem ht]; ring
    rw [hΦx]
    unfold fastg
    split_ifs with h1 h2 h3 h3 h2 h3 h3 <;> norm_num
    exfalso
    have hxv : S.slot x h ∈ v := hcov _ hnot' h3
    apply h2
    refine ⟨S.slot x h, Finset.mem_inter.mpr ⟨?_, hxv⟩⟩
    unfold F Scheme.slot
    exact Finset.mem_image.mpr ⟨S.A x h, by simp [h1], rfl⟩
  calc _ ≤ ∑ k ∈ Finset.range M, (q + (ev S.P (k + 1) Φ hp - ev S.P k Φ hp)) :=
        Finset.sum_le_sum step
    _ = M * q + (ev S.P M Φ hp - ev S.P 0 Φ hp) := by
        rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun k => ev S.P k Φ hp)]
        simp
    _ ≤ M * q + t.card := by
        have h1 : ev S.P M Φ hp ≤ t.card := by
          have := ev_mono S.P M Φ (fun _ => (t.card : ℝ)) hp fun l => by
            simp only [hΦ]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
          rwa [ev_const] at this
        have h2 : 0 ≤ ev S.P 0 Φ hp := by rw [ev_zero]; positivity
        linarith

end WCLB
end OpenAddr

end

section
set_option autoImplicit false
open Finset
namespace OpenAddr
namespace WCLB
variable {n H : ℕ} (P : PMF (Seq n H))

/-- Supermartingale: one step of the i.i.d. process does not increase the expectation. -/
lemma ev_supermart (Z : List (Seq n H) → ℝ)
    (hZ : ∀ l, ∑ h, (P h).toReal * Z (l ++ [h]) ≤ Z l) (k : ℕ) (l : List (Seq n H)) :
    ev P k Z l ≤ Z l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [ev_succ]
    calc ∑ h, (P h).toReal * ev P k Z (l ++ [h]) ≤ ∑ h, (P h).toReal * Z (l ++ [h]) :=
          Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (ih _) (p_nonneg P h)
      _ ≤ Z l := hZ l

/-- Markov's inequality for `ev`: an event on which `Z ≥ c > 0` (with `Z ≥ 0`) has
probability at most `ev Z / c`. -/
lemma ev_markov (k : ℕ) (l : List (Seq n H)) (E : List (Seq n H) → Prop) [DecidablePred E]
    (Z : List (Seq n H) → ℝ) (c : ℝ) (hc : 0 < c) (hZ0 : ∀ x, 0 ≤ Z x)
    (hE : ∀ x, E x → c ≤ Z x) :
    ev P k (fun x => if E x then 1 else 0) l ≤ ev P k Z l / c := by
  rw [le_div_iff₀ hc, mul_comm, ← ev_smul]
  refine ev_mono P k _ _ l fun x => ?_
  split_ifs with h
  · simpa using hE x h
  · simpa using hZ0 x

end WCLB
end OpenAddr

end

section
set_option autoImplicit false
open Finset
namespace OpenAddr
namespace Fun

variable {n H : ℕ}

/-- First index of `h` whose slot is not in `occ` (`0` if there is none). -/
noncomputable def ff (occ : Finset (Fin n)) (h : Seq n (H + 1)) : Fin (H + 1) :=
  if hne : (univ.filter fun i => h i ∉ occ).Nonempty then
    (univ.filter fun i => h i ∉ occ).min' hne else 0

/-- Occupancy of the greedy scheme, by a left fold over the history. -/
noncomputable def occG (l : List (Seq n (H + 1))) : Finset (Fin n) :=
  l.foldl (fun occ h => insert (h (ff occ h)) occ) ∅

/-- The greedy scheme with probe distribution `P`. -/
noncomputable def mkScheme (P : PMF (Seq n (H + 1))) : Scheme n (H + 1) :=
  ⟨P, fun past h => ff (occG past) h⟩

lemma occG_concat (l : List (Seq n (H + 1))) (h : Seq n (H + 1)) :
    occG (l ++ [h]) = insert (h (ff (occG l) h)) (occG l) := by
  simp [occG, List.foldl_append]

lemma occupied_eq (P : PMF (Seq n (H + 1))) (l : List (Seq n (H + 1))) :
    (mkScheme P).occupied l = occG l := by
  induction l using List.reverseRecOn with
  | nil => rw [WCLB.occupied_nil]; rfl
  | append_singleton l h ih =>
    rw [WCLB.occupied_concat, ih, occG_concat]; rfl

lemma ff_spec (occ : Finset (Fin n)) (h : Seq n (H + 1)) (hx : ∃ i, h i ∉ occ) :
    h (ff occ h) ∉ occ ∧ ∀ j, j < ff occ h → h j ∈ occ := by
  have hne : (univ.filter fun i => h i ∉ occ).Nonempty := by
    obtain ⟨i, hi⟩ := hx; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  unfold ff
  rw [dif_pos hne]
  refine ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, fun j hj => ?_⟩
  by_contra hjn
  have := Finset.min'_le (univ.filter fun i => h i ∉ occ) j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjn⟩)
  exact absurd hj (not_lt.mpr this)

lemma ff_greedy (occ : Finset (Fin n)) (h : Seq n (H + 1)) (j : Fin (H + 1))
    (hj : j < ff occ h) : h j ∈ occ := by
  by_cases hx : ∃ i, h i ∉ occ
  · exact (ff_spec occ h hx).2 j hj
  · push Not at hx; exact hx j

lemma greedy (P : PMF (Seq n (H + 1))) : (mkScheme P).Greedy := by
  intro past h i hi
  rw [occupied_eq]
  exact ff_greedy _ h i hi

lemma card_occG (l : List (Seq n (H + 1))) : (occG l).card ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [occG]
  | append_singleton l h ih =>
    rw [occG_concat]
    simp only [List.length_append, List.length_singleton]
    exact (Finset.card_insert_le _ _).trans (by omega)

lemma valid (P : PMF (Seq n (H + 1))) (m : ℕ) (hm : m ≤ n)
    (hP : ∀ h, P h ≠ 0 → ∀ x, ∃ i, h i = x) : (mkScheme P).Valid m := by
  intro past hlen _ h hh
  rw [occupied_eq]
  have hx : ∃ i, h i ∉ occG past := by
    have hcard : (occG past).card < n := (card_occG past).trans_lt (by omega)
    have : ∃ x, x ∉ occG past := by
      by_contra hc
      push Not at hc
      have : (occG past) = Finset.univ := Finset.eq_univ_of_forall hc
      rw [this, Finset.card_univ, Fintype.card_fin] at hcard
      exact lt_irrefl _ hcard
    obtain ⟨x, hx⟩ := this
    obtain ⟨i, rfl⟩ := hP h hh x
    exact ⟨i, hx⟩
  exact (ff_spec _ h hx).1

/-- The probe complexity is at most the number of indices all of whose predecessors are
occupied. -/
lemma cost_le (occ : Finset (Fin n)) (h : Seq n (H + 1)) :
    ((ff occ h : ℕ) : ℝ) + 1 ≤
      ∑ i : Fin (H + 1), (if (∀ j : Fin (H + 1), j < i → h j ∈ occ) then (1 : ℝ) else 0) := by
  rw [Finset.sum_boole]
  have hsub : (Finset.univ.filter fun i : Fin (H + 1) => i ≤ ff occ h) ⊆
      Finset.univ.filter fun i : Fin (H + 1) => ∀ j : Fin (H + 1), j < i → h j ∈ occ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro j hj
    exact ff_greedy occ h j (lt_of_lt_of_le hj hi)
  have hcard : (Finset.univ.filter fun i : Fin (H + 1) => i ≤ ff occ h).card = (ff occ h : ℕ) + 1 := by
    have : (Finset.univ.filter fun i : Fin (H + 1) => i ≤ ff occ h) = Finset.Iic (ff occ h) := by
      ext i; simp
    rw [this, Fin.card_Iic]
  have := Finset.card_le_card hsub
  rw [hcard] at this
  exact_mod_cast this

/-- Expectations under the pushforward of a uniform seed. -/
lemma sum_map_uniform {Ω : Type*} [Fintype Ω] [Nonempty Ω] (φ : Ω → Seq n H)
    (f : Seq n H → ℝ) :
    ∑ h, ((PMF.map φ (PMF.uniformOfFintype Ω)) h).toReal * f h =
      (∑ ω, f (φ ω)) / Fintype.card Ω := by
  classical
  have hP : ∀ h, ((PMF.map φ (PMF.uniformOfFintype Ω)) h).toReal =
      ∑ ω, if φ ω = h then (1 / (Fintype.card Ω : ℝ)) else 0 := by
    intro h
    rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _),
      ENNReal.toReal_sum (fun ω _ => by split_ifs <;> simp)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : φ ω = h
    · simp [hω, PMF.uniformOfFintype_apply]
    · simp [hω, Ne.symm hω]
  simp only [hP, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

end Fun
end OpenAddr

end

section
set_option autoImplicit false
open Finset
namespace OpenAddr
namespace Fun

/-- Number of maps `w : Fin K → α` whose first `k` values lie in `s`. -/
lemma sum_prefix_in {α : Type*} [Fintype α] [DecidableEq α] (K k : ℕ) (hk : k ≤ K)
    (s : Finset α) :
    ∑ w : Fin K → α, (if ∀ j : Fin K, (j : ℕ) < k → w j ∈ s then (1 : ℝ) else 0) =
      (s.card : ℝ) ^ k * (Fintype.card α : ℝ) ^ (K - k) := by
  have h1 : ∀ w : Fin K → α, (if ∀ j : Fin K, (j : ℕ) < k → w j ∈ s then (1 : ℝ) else 0) =
      ∏ j : Fin K, (if (j : ℕ) < k then (if w j ∈ s then (1 : ℝ) else 0) else 1) := by
    intro w
    by_cases hw : ∀ j : Fin K, (j : ℕ) < k → w j ∈ s
    · rw [if_pos hw]
      refine (Finset.prod_eq_one fun j _ => ?_).symm
      split_ifs with h1 h2
      · rfl
      · exact absurd (hw j h1) h2
      · rfl
    · rw [if_neg hw]
      push Not at hw
      obtain ⟨j, hj, hjs⟩ := hw
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hjs])).symm
  simp only [h1]
  rw [← Fintype.prod_sum (fun (j : Fin K) (x : α) =>
    (if (j : ℕ) < k then (if x ∈ s then (1 : ℝ) else 0) else 1))]
  have h2 : ∀ j : Fin K, (∑ x : α, (if (j : ℕ) < k then (if x ∈ s then (1 : ℝ) else 0) else 1)) =
      if (j : ℕ) < k then (s.card : ℝ) else (Fintype.card α : ℝ) := by
    intro j
    split_ifs
    · rw [Finset.sum_boole]; simp
    · simp
  simp only [h2]
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < k then (s.card : ℝ) else (Fintype.card α : ℝ)) K]
  rw [← Finset.prod_range_mul_prod_Ico _ hk]
  rw [Finset.prod_congr rfl (fun j hj => if_pos (Finset.mem_range.mp hj)),
    Finset.prod_congr rfl (fun j hj => if_neg (not_lt.mpr (Finset.mem_Ico.mp hj).1))]
  simp

end Fun
end OpenAddr

end

section
set_option autoImplicit false
open Finset
namespace OpenAddr
namespace Fun

/-- Prefix-occupancy indicator of a probe sequence. -/
noncomputable def pre {n H : ℕ} (occ : Finset (Fin n)) (h : Fin H → Fin n) (i : Fin H) : ℝ :=
  if ∀ j : Fin H, j < i → h j ∈ occ then 1 else 0

/-- Indicator that every probe of a block is occupied. -/
noncomputable def allOcc {n H : ℕ} (occ : Finset (Fin n)) (h : Fin H → Fin n) : ℝ :=
  if ∀ j : Fin H, h j ∈ occ then 1 else 0

lemma pre_le_one {n H : ℕ} (occ : Finset (Fin n)) (h : Fin H → Fin n) (i : Fin H) :
    pre occ h i ≤ 1 := by unfold pre; split_ifs <;> norm_num

lemma pre_nonneg {n H : ℕ} (occ : Finset (Fin n)) (h : Fin H → Fin n) (i : Fin H) :
    0 ≤ pre occ h i := by unfold pre; split_ifs <;> norm_num

lemma allOcc_nonneg {n H : ℕ} (occ : Finset (Fin n)) (h : Fin H → Fin n) :
    0 ≤ allOcc occ h := by unfold allOcc; split_ifs <;> norm_num

/-- Splitting the prefix-sum of an appended sequence into its two blocks. -/
lemma sum_pre_append {n m k : ℕ} (occ : Finset (Fin n)) (u : Fin m → Fin n) (v : Fin k → Fin n) :
    ∑ i, pre occ (Fin.append u v) i =
      ∑ i, pre occ u i + allOcc occ u * ∑ i, pre occ v i := by
  rw [Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold pre
    congr 1
    apply propext
    constructor
    · intro hj j hji
      have := hj (Fin.castAdd k j) (Fin.lt_def.mpr (Fin.lt_def.mp hji))
      simpa using this
    · intro hj j hji
      refine Fin.addCases (fun j' hji' => ?_) (fun j' hji' => ?_) j hji
      · simpa using hj j' (Fin.lt_def.mpr (Fin.lt_def.mp hji'))
      · exfalso
        have h1 := Fin.lt_def.mp hji'
        simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
        omega
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold pre allOcc
    by_cases hu : ∀ j : Fin m, u j ∈ occ
    · rw [if_pos hu, one_mul]
      congr 1
      apply propext
      constructor
      · intro hj j hji
        have := hj (Fin.natAdd m j) (Fin.lt_def.mpr (by
          simp only [Fin.val_natAdd]; have := Fin.lt_def.mp hji; omega))
        simpa using this
      · intro hj j hji
        refine Fin.addCases (fun j' _ => ?_) (fun j' hji' => ?_) j hji
        · simpa using hu j'
        · simpa using hj j' (Fin.lt_def.mpr (by
            have := Fin.lt_def.mp hji'; simp only [Fin.val_natAdd] at this; omega))
    · rw [if_neg hu, zero_mul, if_neg]
      intro hj
      apply hu
      intro j
      have := hj (Fin.castAdd k j) (Fin.lt_def.mpr (by
        simp only [Fin.val_natAdd, Fin.val_castAdd]; omega))
      simpa using this

end Fun
end OpenAddr

end

section
set_option autoImplicit false
open Finset
namespace OpenAddr
namespace Fun

variable {N : ℕ}

/-- Uniform probing with `K` probes, then an enumeration of all `N+1` slots. -/
def useq (K : ℕ) (ω : Fin K → Fin (N + 1)) : Seq (N + 1) (K + N + 1) := fun i =>
  if h : (i : ℕ) < K then ω ⟨i, h⟩ else ⟨(i : ℕ) - K, by omega⟩

lemma useq_surj (K : ℕ) (ω : Fin K → Fin (N + 1)) (x : Fin (N + 1)) : ∃ i, useq K ω i = x :=
  ⟨⟨K + x, by omega⟩, by simp [useq]⟩

/-- Probability (count) that the first `i` probes are all occupied. -/
lemma count_prefix (K : ℕ) (occ : Finset (Fin (N + 1))) (i : Fin (K + N + 1)) :
    ∑ ω : Fin K → Fin (N + 1),
      (if ∀ j : Fin (K + N + 1), j < i → useq K ω j ∈ occ then (1 : ℝ) else 0) ≤
      (occ.card : ℝ) ^ (min (i : ℕ) K) * ((N + 1 : ℕ) : ℝ) ^ (K - min (i : ℕ) K) := by
  have hs := sum_prefix_in K (min (i : ℕ) K) (min_le_right _ _) occ
  rw [Fintype.card_fin] at hs
  rw [← hs]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso; apply h2
    intro j hj
    have := h1 ⟨j, by omega⟩ (by show (j : ℕ) < i; omega)
    simpa [useq, j.2] using this
  · norm_num
  · exact le_rfl

end Fun
end OpenAddr

namespace OpenAddr
namespace Fun
variable {N : ℕ}

lemma sum_min_pow (K N : ℕ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∑ i : Fin (K + N + 1), ρ ^ (min (i : ℕ) K) ≤ 1 / (1 - ρ) + (N + 1) * ρ ^ K := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ρ ^ (min i K)) (K + N + 1),
    ← Finset.sum_range_add_sum_Ico _ (show K ≤ K + N + 1 by omega)]
  have e1 : ∑ i ∈ Finset.range K, ρ ^ (min i K) = ∑ i ∈ Finset.range K, ρ ^ i :=
    Finset.sum_congr rfl fun i hi => by rw [min_eq_left (Finset.mem_range.mp hi).le]
  have e2 : ∑ i ∈ Finset.Ico K (K + N + 1), ρ ^ (min i K) = (N + 1) * ρ ^ K := by
    rw [Finset.sum_congr rfl fun i hi => by rw [min_eq_right (Finset.mem_Ico.mp hi).1]]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    congr 1; push_cast [show K + N + 1 - K = N + 1 by omega]; ring
  rw [e1, e2, geom_sum_eq h1.ne]
  have : (ρ ^ K - 1) / (ρ - 1) ≤ 1 / (1 - ρ) := by
    rw [show (ρ ^ K - 1) / (ρ - 1) = (1 - ρ ^ K) / (1 - ρ) by
      rw [← neg_sub (ρ ^ K), ← neg_sub ρ, neg_div_neg_eq]]
    apply div_le_div_of_nonneg_right _ (by linarith)
    have := pow_nonneg h0 K; linarith
  linarith

/-- Expected probe complexity of uniform probing given an occupancy of size `c < N+1`. -/
lemma uniform_cost (K : ℕ) (occ : Finset (Fin (N + 1))) (hc : occ.card < N + 1) :
    (∑ ω : Fin K → Fin (N + 1), (((ff occ (useq K ω) : ℕ) : ℝ) + 1)) / ((N + 1 : ℕ) : ℝ) ^ K ≤
      1 / (1 - (occ.card : ℝ) / (N + 1)) + (N + 1) * ((occ.card : ℝ) / (N + 1)) ^ K := by
  have hn : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  set ρ := (occ.card : ℝ) / (N + 1) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    rw [hρ, div_lt_one (by positivity)]; exact_mod_cast hc
  refine le_trans ?_ (sum_min_pow K N ρ hρ0 hρ1)
  rw [div_le_iff₀ (by positivity)]
  calc ∑ ω : Fin K → Fin (N + 1), (((ff occ (useq K ω) : ℕ) : ℝ) + 1)
      ≤ ∑ ω : Fin K → Fin (N + 1), ∑ i : Fin (K + N + 1),
          (if ∀ j : Fin (K + N + 1), j < i → useq K ω j ∈ occ then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun ω _ => cost_le occ (useq K ω)
    _ = ∑ i : Fin (K + N + 1), ∑ ω : Fin K → Fin (N + 1),
          (if ∀ j : Fin (K + N + 1), j < i → useq K ω j ∈ occ then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ ≤ ∑ i : Fin (K + N + 1),
          (occ.card : ℝ) ^ (min (i : ℕ) K) * ((N + 1 : ℕ) : ℝ) ^ (K - min (i : ℕ) K) :=
        Finset.sum_le_sum fun i _ => count_prefix K occ i
    _ = (∑ i : Fin (K + N + 1), ρ ^ (min (i : ℕ) K)) * ((N + 1 : ℕ) : ℝ) ^ K := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hm : min (i : ℕ) K ≤ K := min_le_right _ _
        rw [hρ, div_pow, show ((N : ℝ) + 1) = ((N + 1 : ℕ) : ℝ) by push_cast; ring]
        rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_assoc, ← pow_add,
          Nat.sub_add_cancel hm]

end Fun
end OpenAddr

namespace OpenAddr
namespace Fun

lemma num_ratio (n a c : ℕ) (hc : c < n - n / 2 ^ a) :
    (n : ℝ) ≤ 2 ^ a * ((n : ℝ) - c) := by
  have h1 : n / 2 ^ a + 1 ≤ n - c := by omega
  have h2 : n < 2 ^ a * (n / 2 ^ a + 1) := Nat.lt_mul_div_succ n (by positivity)
  have h3 : n ≤ 2 ^ a * (n - c) := le_trans h2.le (Nat.mul_le_mul_left _ h1)
  have hcn : c ≤ n := le_of_lt (lt_of_lt_of_le hc (Nat.sub_le _ _))
  have : ((n - c : ℕ) : ℝ) = (n : ℝ) - c := by push_cast [hcn]; ring
  rw [← this]; exact_mod_cast h3

lemma num_tail (N a c : ℕ) (hc : c < (N + 1) - (N + 1) / 2 ^ a) :
    ((N : ℝ) + 1) * ((c : ℝ) / (N + 1)) ^ ((N + 1) * 2 ^ a) ≤ 1 := by
  have hr := num_ratio (N + 1) a c hc
  push_cast at hr
  have hpos : (0 : ℝ) < N + 1 := by positivity
  have h2a : (0 : ℝ) < 2 ^ a := by positivity
  have hρ : (c : ℝ) / (N + 1) ≤ 1 - 1 / 2 ^ a := by
    rw [div_le_iff₀ hpos]
    have : ((N : ℝ) + 1) / 2 ^ a ≤ (N + 1) - c := by rw [div_le_iff₀ h2a]; linarith
    have e : (1 - 1 / 2 ^ a) * ((N : ℝ) + 1) = (N + 1) - (N + 1) / 2 ^ a := by ring
    linarith
  have hρ0 : 0 ≤ (c : ℝ) / (N + 1) := by positivity
  have hexp : (1 - 1 / (2 : ℝ) ^ a) ≤ Real.exp (-(1 / 2 ^ a)) := by
    have := Real.add_one_le_exp (-(1 / (2 : ℝ) ^ a)); linarith
  have h1 : ((c : ℝ) / (N + 1)) ^ ((N + 1) * 2 ^ a) ≤ Real.exp (-((N : ℝ) + 1)) := by
    calc ((c : ℝ) / (N + 1)) ^ ((N + 1) * 2 ^ a) ≤ (Real.exp (-(1 / 2 ^ a))) ^ ((N + 1) * 2 ^ a) :=
          pow_le_pow_left₀ hρ0 (hρ.trans hexp) _
      _ = Real.exp (-((N : ℝ) + 1)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have h2 : ((N : ℝ) + 1) * Real.exp (-((N : ℝ) + 1)) ≤ 1 := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    have := Real.add_one_le_exp ((N : ℝ) + 1); linarith
  calc _ ≤ ((N : ℝ) + 1) * Real.exp (-((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 hpos.le
    _ ≤ 1 := h2

/-- The uniform-probing scheme: `K = (N+1) 2^a` uniform probes, then an enumeration. -/
noncomputable def uScheme (N a : ℕ) : Scheme (N + 1) ((N + 1) * 2 ^ a + N + 1) :=
  mkScheme (PMF.map (useq ((N + 1) * 2 ^ a)) (PMF.uniformOfFintype _))

lemma uScheme_valid (N a m : ℕ) (hm : m ≤ N + 1) : (uScheme N a).Valid m := by
  refine valid _ m hm fun h hh x => ?_
  have hs : h ∈ (PMF.map (useq ((N + 1) * 2 ^ a))
      (PMF.uniformOfFintype (Fin ((N + 1) * 2 ^ a) → Fin (N + 1)))).support :=
    (PMF.mem_support_iff _ _).mpr hh
  rw [PMF.support_map] at hs
  obtain ⟨ω, _, rfl⟩ := hs
  exact useq_surj _ _ x

lemma uScheme_greedy (N a : ℕ) : (uScheme N a).Greedy := greedy _

lemma uScheme_expY (N a t : ℕ) (ht : t < (N + 1) - (N + 1) / 2 ^ a) :
    (uScheme N a).expY t ≤ 2 ^ a + 1 := by
  rw [WCLB.expY_eq]
  have hb := WCLB.ev_mono_supp (uScheme N a).P t
    (fun l => ∑ h, ((uScheme N a).P h).toReal * ((((uScheme N a).A l h : ℕ) : ℝ) + 1))
    (fun _ => (2 : ℝ) ^ a + 1) [] ?_
  · rwa [WCLB.ev_const] at hb
  intro e he _
  simp only [List.nil_append]
  show ∑ h, ((PMF.map (useq ((N + 1) * 2 ^ a)) (PMF.uniformOfFintype _)) h).toReal *
      (((ff (occG e) h : ℕ) : ℝ) + 1) ≤ 2 ^ a + 1
  rw [sum_map_uniform]
  have hcard : (occG e).card < (N + 1) - (N + 1) / 2 ^ a := (card_occG e).trans_lt (he ▸ ht)
  have hc1 : (occG e).card < N + 1 := lt_of_lt_of_le hcard (Nat.sub_le _ _)
  have hu := uniform_cost ((N + 1) * 2 ^ a) (occG e) hc1
  simp only [Fintype.card_fun, Fintype.card_fin] at hu ⊢
  push_cast at hu ⊢
  refine hu.trans ?_
  have hr := num_ratio (N + 1) a _ hcard
  have ht2 := num_tail N a _ hcard
  push_cast at hr
  have hpos : (0 : ℝ) < N + 1 := by positivity
  have hd : 0 < ((N : ℝ) + 1) - (occG e).card := by
    have : ((occG e).card : ℝ) < N + 1 := by exact_mod_cast hc1
    linarith
  have h1 : 1 / (1 - ((occG e).card : ℝ) / (N + 1)) ≤ 2 ^ a := by
    rw [show 1 - ((occG e).card : ℝ) / (N + 1) = ((N + 1) - (occG e).card) / (N + 1) by
      field_simp]
    rw [one_div_div, div_le_iff₀ hd]; linarith
  linarith

end Fun
end OpenAddr

end

section
set_option autoImplicit false
open Finset
namespace OpenAddr
namespace Fnl

variable {α β r K N : ℕ} {B : Fin α → ℕ}

abbrev Sl (α β r : ℕ) (B : Fin α → ℕ) := (Σ i : Fin α, Fin (B i) × Fin β) ⊕ Fin r
abbrev Hl (α β K N : ℕ) := α * β + (1 + (K + N))
abbrev Om (α r K N : ℕ) (B : Fin α → ℕ) := (∀ i, Fin (B i)) × Fin r × (Fin K → Fin (N + 1))

/-- level block of the probe sequence -/
def lvl (e : Sl α β r B ≃ Fin (N + 1)) (w : ∀ i, Fin (B i)) : Fin (α * β) → Fin (N + 1) :=
  fun k => e (Sum.inl ⟨(finProdFinEquiv.symm k).1, (w _, (finProdFinEquiv.symm k).2)⟩)

def seq (e : Sl α β r B ≃ Fin (N + 1)) (ω : Om α r K N B) : Seq (N + 1) (Hl α β K N + 1) :=
  (Fin.append (lvl e ω.1) (Fin.append (fun _ : Fin 1 => e (Sum.inr ω.2.1)) (Fun.useq K ω.2.2)) :
    Fin (α * β + (1 + (K + N + 1))) → Fin (N + 1))

def lv (h : Seq (N + 1) (Hl α β K N + 1)) (i : Fin α) (p : Fin β) : Fin (N + 1) :=
  h (Fin.castAdd (1 + (K + N + 1)) (finProdFinEquiv (i, p)) : Fin (α * β + (1 + (K + N + 1))))

def rpr (h : Seq (N + 1) (Hl α β K N + 1)) : Fin (N + 1) :=
  h (Fin.natAdd (α * β) (⟨0, by omega⟩ : Fin (1 + (K + N + 1))))

def reach (occ : Finset (Fin (N + 1))) (h : Seq (N + 1) (Hl α β K N + 1)) (i : ℕ) : Prop :=
  ∀ i' : Fin α, (i' : ℕ) < i → ∀ p, lv h i' p ∈ occ

def inB (e : Sl α β r B ≃ Fin (N + 1)) (h : Seq (N + 1) (Hl α β K N + 1)) (i : Fin α) (b : Fin (B i)) :
    Prop := ∀ p, lv h i p = e (Sum.inl ⟨i, (b, p)⟩)

variable (e : Sl α β r B ≃ Fin (N + 1))

lemma lv_seq (ω : Om α r K N B) (i : Fin α) (p : Fin β) :
    lv (seq e ω) i p = e (Sum.inl ⟨i, (ω.1 i, p)⟩) := by
  simp only [lv, seq, lvl, Fin.append_left]
  rw [Equiv.symm_apply_apply]

lemma rpr_seq (ω : Om α r K N B) : rpr (seq e ω) = e (Sum.inr ω.2.1) := by
  simp only [rpr, seq, Fin.append_right]
  exact Fin.append_left (fun _ : Fin 1 => e (Sum.inr ω.2.1)) (Fun.useq K ω.2.2) 0

lemma seq_surj (ω : Om α r K N B) (x : Fin (N + 1)) : ∃ i, seq e ω i = x := by
  obtain ⟨j, hj⟩ := Fun.useq_surj K ω.2.2 x
  refine ⟨(Fin.natAdd (α * β) (Fin.natAdd 1 j) : Fin (α * β + (1 + (K + N + 1)))), ?_⟩
  simp only [seq, Fin.append_right]; exact hj

lemma inB_seq (hβ : 0 < β) (ω : Om α r K N B) (i : Fin α) (b : Fin (B i)) :
    inB e (seq e ω) i b ↔ ω.1 i = b := by
  constructor
  · intro h
    have := h ⟨0, hβ⟩
    rw [lv_seq] at this
    have := e.injective this
    simp at this
    exact this
  · rintro rfl p; exact lv_seq e ω i p



/-- index of level probe `(i, p)` -/
def li (i : Fin α) (p : Fin β) : Fin (Hl α β K N + 1) :=
  (Fin.castAdd (1 + (K + N + 1)) (finProdFinEquiv (i, p)) : Fin (α * β + (1 + (K + N + 1))))

lemma lv_eq (h : Seq (N + 1) (Hl α β K N + 1)) (i : Fin α) (p : Fin β) :
    lv h i p = h (li (K := K) (N := N) i p) := rfl

lemma li_val (i : Fin α) (p : Fin β) : ((li (K := K) (N := N) i p : Fin _) : ℕ) = p + β * i := by
  simp [li, finProdFinEquiv]

lemma li_le {i i' : Fin α} {p p' : Fin β}
    (hle : ((li (K := K) (N := N) i p : Fin _) : ℕ) ≤ li (K := K) (N := N) i' p') : i ≤ i' := by
  rw [li_val, li_val] at hle
  have hp := p.2; have hp' := p'.2
  have : β * i < β * (i' + 1) := by rw [mul_add]; omega
  have := Nat.lt_of_mul_lt_mul_left this
  exact Fin.le_def.mpr (by omega)

lemma exists_li (f : Fin (Hl α β K N + 1)) (hf : (f : ℕ) < α * β) :
    ∃ i p, f = li (K := K) (N := N) i p := by
  refine ⟨(finProdFinEquiv.symm (⟨f, hf⟩ : Fin (α * β))).1,
    (finProdFinEquiv.symm (⟨f, hf⟩ : Fin (α * β))).2, ?_⟩
  apply Fin.ext
  simp only [li, Prod.mk.eta, Equiv.apply_symm_apply, Fin.val_castAdd]

lemma li_lt (i : Fin α) (p : Fin β) : ((li (K := K) (N := N) i p : Fin _) : ℕ) < α * β := by
  simp only [li, Fin.val_castAdd]; exact (finProdFinEquiv (i, p)).2

lemma ff_le (occ : Finset (Fin (N + 1))) (h : Seq (N + 1) (Hl α β K N + 1))
    (j : Fin (Hl α β K N + 1)) (hj : h j ∉ occ) : Fun.ff occ h ≤ j := by
  by_contra hc
  exact hj (Fun.ff_greedy occ h j (lt_of_not_ge hc))

section loc
variable (occ : Finset (Fin (N + 1))) (h : Seq (N + 1) (Hl α β K N + 1))
  (hfree : ∃ j, h j ∉ occ)
include hfree

omit hfree in
lemma loc_lt (i : ℕ) (hr : ¬ reach occ h i) :
    ∃ (i' : Fin α) (p : Fin β), (i' : ℕ) < i ∧ h (Fun.ff occ h) = lv h i' p := by
  simp only [reach, not_forall] at hr
  obtain ⟨i1, hi1, p1, hp1⟩ := hr
  have hle := ff_le occ h _ hp1
  have hlt : ((Fun.ff occ h : Fin _) : ℕ) < α * β :=
    lt_of_le_of_lt (Fin.le_def.mp hle) (li_lt (K := K) (N := N) i1 p1)
  obtain ⟨i', p', he⟩ := exists_li (Fun.ff occ h) hlt
  rw [he] at hle
  refine ⟨i', p', lt_of_le_of_lt (Fin.le_def.mp (li_le (Fin.le_def.mp hle))) hi1, ?_⟩
  rw [he]; rfl

omit hfree in
lemma loc_lt_alpha (hr : ¬ reach occ h α) : ((Fun.ff occ h : Fin _) : ℕ) < α * β := by
  simp only [reach, not_forall] at hr
  obtain ⟨i1, _, p1, hp1⟩ := hr
  exact lt_of_le_of_lt (Fin.le_def.mp (ff_le occ h _ hp1)) (li_lt (K := K) (N := N) i1 p1)

lemma loc_ge (i : ℕ) (hr : reach occ h i) (hlt : ((Fun.ff occ h : Fin _) : ℕ) < α * β) :
    ∃ (i' : Fin α) (p : Fin β), i ≤ (i' : ℕ) ∧ h (Fun.ff occ h) = lv h i' p := by
  obtain ⟨i', p', he⟩ := exists_li (Fun.ff occ h) hlt
  refine ⟨i', p', ?_, by rw [he]; rfl⟩
  by_contra hc
  have h1 := hr i' (by omega) p'
  have h2 := (Fun.ff_spec occ h hfree).1
  rw [he] at h2
  exact h2 h1

lemma loc_R (hr : reach occ h α) (hR : rpr h ∉ occ) : h (Fun.ff occ h) = rpr h := by
  have hle := ff_le occ h _ hR
  have hge : α * β ≤ ((Fun.ff occ h : Fin _) : ℕ) := by
    by_contra hc
    obtain ⟨i', p', he⟩ := exists_li (Fun.ff occ h) (by omega)
    have h2 := (Fun.ff_spec occ h hfree).1
    rw [he] at h2
    exact h2 (hr i' i'.2 p')
  have : Fun.ff occ h = (Fin.natAdd (α * β) (⟨0, by omega⟩ : Fin (1 + (K + N + 1))) : Fin _) := by
    apply Fin.ext
    have := Fin.le_def.mp hle
    simp only [Fin.val_natAdd] at this ⊢
    omega
  rw [this]; rfl

lemma loc_bkt (i : Fin α) (p : Fin β) (hr : reach occ h i) (hp : lv h i p ∉ occ) :
    ∃ p', h (Fun.ff occ h) = lv h i p' := by
  have hle := ff_le occ h _ hp
  have hlt : ((Fun.ff occ h : Fin _) : ℕ) < α * β :=
    lt_of_le_of_lt (Fin.le_def.mp hle) (li_lt (K := K) (N := N) i p)
  obtain ⟨i', p', he⟩ := exists_li (Fun.ff occ h) hlt
  have h1 : i' ≤ i := by rw [he] at hle; exact li_le (Fin.le_def.mp hle)
  obtain ⟨i'', p'', hi'', he''⟩ := loc_ge occ h hfree i hr hlt
  rw [he] at he''
  have h3 : i' = i := by
    by_contra hc
    have hlt' : (i' : ℕ) < i := lt_of_le_of_ne (Fin.le_def.mp h1) (fun h => hc (Fin.ext h))
    have h2 := (Fun.ff_spec occ h hfree).1
    rw [he] at h2
    exact h2 (hr i' hlt' p')
  subst h3
  exact ⟨p', by rw [he]; rfl⟩

end loc

end Fnl
end OpenAddr

end

section
set_option autoImplicit false
open Finset Classical
namespace OpenAddr
namespace Fnl

section cnt
variable {n H : ℕ}

noncomputable def cntA (p : List (Seq n H) → Seq n H → Prop) : List (Seq n H) → List (Seq n H) → ℕ
  | _, [] => 0
  | pre, h :: rest => (if p pre h then 1 else 0) + cntA p (pre ++ [h]) rest

noncomputable def cnt (p : List (Seq n H) → Seq n H → Prop) (l : List (Seq n H)) : ℕ := cntA p [] l

lemma cntA_concat (p : List (Seq n H) → Seq n H → Prop) (l : List (Seq n H)) (h : Seq n H)
    (pre : List (Seq n H)) :
    cntA p pre (l ++ [h]) = cntA p pre l + if p (pre ++ l) h then 1 else 0 := by
  induction l generalizing pre with
  | nil => simp [cntA]
  | cons g l ih =>
    simp only [List.cons_append, cntA, ih, List.append_assoc, List.nil_append, List.cons_append]
    omega

@[simp] lemma cnt_nil (p : List (Seq n H) → Seq n H → Prop) : cnt p [] = 0 := rfl

lemma cnt_concat (p : List (Seq n H) → Seq n H → Prop) (l : List (Seq n H)) (h : Seq n H) :
    cnt p (l ++ [h]) = cnt p l + if p l h then 1 else 0 := by
  simp [cnt, cntA_concat]

lemma cnt_le_length (p : List (Seq n H) → Seq n H → Prop) (l : List (Seq n H)) :
    cnt p l ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l h ih => rw [cnt_concat]; simp; split_ifs <;> omega

lemma cnt_mono (p q : List (Seq n H) → Seq n H → Prop) (hpq : ∀ l h, p l h → q l h)
    (l : List (Seq n H)) : cnt p l ≤ cnt q l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l h ih =>
    rw [cnt_concat, cnt_concat]
    by_cases hp : p l h
    · rw [if_pos hp, if_pos (hpq l h hp)]; omega
    · rw [if_neg hp]; split_ifs <;> omega

end cnt

variable {α β r K N : ℕ} {B : Fin α → ℕ} (e : Sl α β r B ≃ Fin (N + 1))

noncomputable def cntR (P : Sl α β r B → Prop) (occ : Finset (Fin (N + 1))) : ℕ :=
  (univ.filter fun s => P s ∧ e s ∈ occ).card

lemma cntR_insert (P : Sl α β r B → Prop) (occ : Finset (Fin (N + 1))) (s : Sl α β r B)
    (hs : e s ∉ occ) (hP : P s) : cntR e P (insert (e s) occ) = cntR e P occ + 1 := by
  unfold cntR
  rw [← Finset.card_insert_of_notMem (s := univ.filter fun s => P s ∧ e s ∈ occ) (a := s)
    (by simp [hs])]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨hx, h1 | h1⟩
    · left; exact e.injective h1
    · right; exact ⟨hx, h1⟩
  · rintro (rfl | ⟨hx, h1⟩)
    · exact ⟨hP, Or.inl rfl⟩
    · exact ⟨hx, Or.inr h1⟩

lemma cntR_mono (P : Sl α β r B → Prop) (occ occ' : Finset (Fin (N + 1))) (h : occ ⊆ occ') :
    cntR e P occ ≤ cntR e P occ' := by
  unfold cntR
  refine Finset.card_le_card fun x => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun ⟨h1, h2⟩ => ⟨h1, h h2⟩

lemma cntR_le (P : Sl α β r B → Prop) (occ : Finset (Fin (N + 1))) :
    cntR e P occ ≤ (univ.filter P).card := by
  unfold cntR
  refine Finset.card_le_card fun x => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun ⟨h1, _⟩ => h1

/-- Histories made of probe sequences of the construction. -/
def Good (l : List (Seq (N + 1) (Hl α β K N + 1))) : Prop := ∀ g ∈ l, ∃ ω : Om α r K N B, g = seq e ω

def low (i : ℕ) : Sl α β r B → Prop
  | Sum.inl s => (s.1 : ℕ) < i
  | Sum.inr _ => False

def high (i : ℕ) : Sl α β r B → Prop
  | Sum.inl s => i ≤ (s.1 : ℕ)
  | Sum.inr _ => False

def isR : Sl α β r B → Prop
  | Sum.inl _ => False
  | Sum.inr _ => True

def bk (i : Fin α) (b : Fin (B i)) (s : Sl α β r B) : Prop := ∃ p, s = Sum.inl ⟨i, (b, p)⟩

abbrev Sq (α β K N : ℕ) := Seq (N + 1) (Hl α β K N + 1)

noncomputable def pX (i : ℕ) (l : List (Sq α β K N)) (h : Sq α β K N) : Prop :=
  reach (Fun.occG l) h i
noncomputable def pH (i : Fin α) (b : Fin (B i)) (l : List (Sq α β K N)) (h : Sq α β K N) : Prop :=
  reach (Fun.occG l) h i ∧ inB e h i b
noncomputable def pW (α : ℕ) (l : List (Sq α β K N)) (h : Sq α β K N) : Prop :=
  reach (Fun.occG l) h α ∧ rpr h ∈ Fun.occG l

lemma occG_mono (l : List (Sq α β K N)) (h : Sq α β K N) : Fun.occG l ⊆ Fun.occG (l ++ [h]) := by
  rw [Fun.occG_concat]; exact Finset.subset_insert _ _

lemma hfree_of (ω : Om α r K N B) (occ : Finset (Fin (N + 1))) (hc : occ.card < N + 1) :
    ∃ j, seq e ω j ∉ occ := by
  have : ∃ x, x ∉ occ := by
    by_contra hc'
    push Not at hc'
    have : occ = Finset.univ := Finset.eq_univ_of_forall hc'
    rw [this, Finset.card_univ, Fintype.card_fin] at hc
    exact lt_irrefl _ hc
  obtain ⟨x, hx⟩ := this
  obtain ⟨j, rfl⟩ := seq_surj e ω x
  exact ⟨j, hx⟩

lemma good_init {l : List (Sq α β K N)} {h : Sq α β K N} (hg : Good e (l ++ [h])) :
    Good e l ∧ ∃ ω, h = seq e ω :=
  ⟨fun g hgl => hg g (List.mem_append_left _ hgl), hg h (by simp)⟩

end Fnl
end OpenAddr

end

section
set_option autoImplicit false
open Finset Classical
namespace OpenAddr
namespace Fnl

variable {α β r K N : ℕ} {B : Fin α → ℕ} (e : Sl α β r B ≃ Fin (N + 1))

lemma cntR_step (P : Sl α β r B → Prop) (occ : Finset (Fin (N + 1))) (h : Sq α β K N)
    (hfree : ∃ j, h j ∉ occ) (s : Sl α β r B) (hs : h (Fun.ff occ h) = e s) (hP : P s) :
    cntR e P (insert (h (Fun.ff occ h)) occ) = cntR e P occ + 1 := by
  have h1 := (Fun.ff_spec occ h hfree).1
  rw [hs] at h1 ⊢
  exact cntR_insert e P occ s h1 hP

/-- Generic induction over good histories of length at most `N + 1`. -/
lemma good_induct (Q : List (Sq α β K N) → Prop) (h0 : Q [])
    (hs : ∀ l h (ω : Om α r K N B), Good e l → h = seq e ω → (Fun.occG l).card < N + 1 → Q l →
      Q (l ++ [h])) :
    ∀ l : List (Sq α β K N), Good e l → l.length ≤ N + 1 → Q l := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _ _; exact h0
  | append_singleton l h ih =>
    intro hg hlen
    obtain ⟨hgl, ω, hω⟩ := good_init e hg
    simp only [List.length_append, List.length_singleton] at hlen
    exact hs l h ω hgl hω (lt_of_le_of_lt (Fun.card_occG l) (by omega)) (ih hgl (by omega))

lemma inv_card : ∀ l : List (Sq α β K N), Good e l → l.length ≤ N + 1 → (Fun.occG l).card = l.length := by
  refine good_induct e _ (by simp [Fun.occG]) ?_
  intro l h ω _ hω hc ih
  have hfree := hfree_of e ω _ hc
  subst hω
  rw [Fun.occG_concat, Finset.card_insert_of_notMem (Fun.ff_spec _ _ hfree).1, ih]
  simp

lemma inv1 (i : ℕ) : ∀ l : List (Sq α β K N), Good e l → l.length ≤ N + 1 →
    l.length ≤ cnt (pX i) l + cntR e (low i) (Fun.occG l) := by
  refine good_induct e _ (by simp) ?_
  intro l h ω _ hω hc ih
  have hfree := hfree_of e ω _ hc
  rw [cnt_concat, Fun.occG_concat]
  simp only [List.length_append, List.length_singleton]
  by_cases hp : pX i l h
  · rw [if_pos hp]
    have := cntR_mono e (low i) _ _ (Finset.subset_insert (h (Fun.ff (Fun.occG l) h)) (Fun.occG l))
    omega
  · rw [if_neg hp]
    subst hω
    obtain ⟨i', p, hi', hsl⟩ := loc_lt (Fun.occG l) (seq e ω) i hp
    rw [lv_seq] at hsl
    rw [cntR_step e (low i) _ _ hfree _ hsl hi']
    omega

lemma inv5 (i : ℕ) : ∀ l : List (Sq α β K N), Good e l → l.length ≤ N + 1 →
    cnt (pX i) l ≤ cntR e (high i) (Fun.occG l) + cnt (pX α) l := by
  refine good_induct e _ (by simp) ?_
  intro l h ω _ hω hc ih
  have hfree := hfree_of e ω _ hc
  rw [cnt_concat, cnt_concat, Fun.occG_concat]
  have hmono := cntR_mono e (high i) _ _
    (Finset.subset_insert (h (Fun.ff (Fun.occG l) h)) (Fun.occG l))
  by_cases hp : pX i l h
  · rw [if_pos hp]
    by_cases ha : pX α l h
    · rw [if_pos ha]; omega
    · rw [if_neg ha]
      subst hω
      obtain ⟨i', p, hi', hsl⟩ := loc_ge (Fun.occG l) (seq e ω) hfree i hp
        (loc_lt_alpha (Fun.occG l) (seq e ω) ha)
      rw [lv_seq] at hsl
      rw [cntR_step e (high i) _ _ hfree _ hsl hi']
      omega
  · rw [if_neg hp]; split_ifs <;> omega

lemma inv3 : ∀ l : List (Sq α β K N), Good e l → l.length ≤ N + 1 →
    cnt (pX α) l ≤ cntR e isR (Fun.occG l) + cnt (pW α) l := by
  refine good_induct e _ (by simp) ?_
  intro l h ω _ hω hc ih
  have hfree := hfree_of e ω _ hc
  rw [cnt_concat, cnt_concat, Fun.occG_concat]
  have hmono := cntR_mono e isR _ _
    (Finset.subset_insert (h (Fun.ff (Fun.occG l) h)) (Fun.occG l))
  by_cases hp : pX α l h
  · rw [if_pos hp]
    by_cases hw : pW α l h
    · rw [if_pos hw]; omega
    · rw [if_neg hw]
      have hR : rpr h ∉ Fun.occG l := fun hh => hw ⟨hp, hh⟩
      subst hω
      have hsl := loc_R (Fun.occG l) (seq e ω) hfree hp hR
      rw [rpr_seq] at hsl
      rw [cntR_step e isR _ _ hfree _ hsl trivial]
      omega
  · rw [if_neg hp]; split_ifs <;> omega

lemma full_bk (i : Fin α) (b : Fin (B i)) (occ : Finset (Fin (N + 1)))
    (hf : ∀ p, e (Sum.inl ⟨i, (b, p)⟩) ∈ occ) : β ≤ cntR e (bk i b) occ := by
  unfold cntR
  have : (univ.image fun p : Fin β => (Sum.inl ⟨i, (b, p)⟩ : Sl α β r B)) ⊆
      univ.filter fun s => bk i b s ∧ e s ∈ occ := by
    intro s hs
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hs
    obtain ⟨p, rfl⟩ := hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨p, rfl⟩, hf p⟩
  have h2 := Finset.card_le_card this
  rw [Finset.card_image_of_injective _ (by intro p q hpq; simpa using hpq)] at h2
  simpa using h2

lemma inv2 (i : Fin α) (b : Fin (B i)) : ∀ l : List (Sq α β K N), Good e l → l.length ≤ N + 1 →
    min β (cnt (pH e i b) l) ≤ cntR e (bk i b) (Fun.occG l) := by
  refine good_induct e _ (by simp) ?_
  intro l h ω _ hω hc ih
  have hfree := hfree_of e ω _ hc
  rw [cnt_concat, Fun.occG_concat]
  have hmono := cntR_mono e (bk i b) _ _
    (Finset.subset_insert (h (Fun.ff (Fun.occG l) h)) (Fun.occG l))
  by_cases hp : pH e i b l h
  · rw [if_pos hp]
    obtain ⟨hr, hb⟩ := hp
    by_cases hfull : ∀ p, lv h i p ∈ Fun.occG l
    · have := full_bk e i b (Fun.occG l) fun p => by rw [← hb p]; exact hfull p
      omega
    · push Not at hfull
      obtain ⟨p, hp⟩ := hfull
      obtain ⟨p', hsl⟩ := loc_bkt (Fun.occG l) h (hω ▸ hfree) i p hr hp
      rw [hb p'] at hsl
      rw [cntR_step e (bk i b) _ _ (hω ▸ hfree) _ hsl ⟨p', rfl⟩]
      omega
  · rw [if_neg hp]; omega

end Fnl
end OpenAddr

end

section
set_option autoImplicit false
open Finset Classical
namespace OpenAddr
namespace Fnl
open WCLB

section evcnt
variable {n H : ℕ} (P : PMF (Seq n H))

lemma ev_cnt (p : List (Seq n H) → Seq n H → Prop) (k : ℕ) (l : List (Seq n H)) :
    ev P k (fun x => (cnt p x : ℝ)) l = (cnt p l : ℝ) +
      ∑ s ∈ range k, ev P s (fun x => ∑ h, (P h).toReal * (if p x h then (1 : ℝ) else 0)) l := by
  induction k with
  | zero => simp [ev_zero]
  | succ k ih =>
    rw [ev_succ', Finset.sum_range_succ, ← add_assoc, ← ih, ← ev_add]
    congr 1
    funext x
    simp only [cnt_concat]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, sum_p, one_mul]

/-- expectation is monotone in time for quantities monotone along histories -/
lemma ev_time_mono (f : List (Seq n H) → ℝ) (hf : ∀ l e, f l ≤ f (l ++ e)) (t m : ℕ) (htm : t ≤ m) :
    ev P t f [] ≤ ev P m f [] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htm
  rw [ev_comp]
  refine ev_mono P t _ _ [] fun x => ?_
  have := ev_mono_supp P d (fun _ => f x) f x (fun e' _ _ => hf x e')
  rwa [ev_const] at this

end evcnt

variable {α β r K N : ℕ} {B : Fin α → ℕ} (e : Sl α β r B ≃ Fin (N + 1))

lemma reach_seq (occ : Finset (Fin (N + 1))) (ω : Om α r K N B) (i : ℕ) :
    reach occ (seq e ω) i ↔ ∀ i' : Fin α, (i' : ℕ) < i → ∀ p, e (Sum.inl ⟨i', (ω.1 i', p)⟩) ∈ occ := by
  simp only [reach, lv_seq]

/-- swap the values `b, b'` of coordinate `i` -/
def swp (i : Fin α) (b b' : Fin (B i)) : Equiv.Perm (∀ j, Fin (B j)) :=
  Function.Involutive.toPerm (fun w => Function.update w i (Equiv.swap b b' (w i))) (by
    intro w
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj])

lemma swp_apply_ne (i : Fin α) (b b' : Fin (B i)) (w : ∀ j, Fin (B j)) (j : Fin α) (hj : j ≠ i) :
    swp i b b' w j = w j := by
  show Function.update w i (Equiv.swap b b' (w i)) j = w j
  rw [Function.update_of_ne hj]

lemma swp_apply_self (i : Fin α) (b b' : Fin (B i)) (w : ∀ j, Fin (B j)) :
    swp i b b' w i = Equiv.swap b b' (w i) := by
  show Function.update w i (Equiv.swap b b' (w i)) i = _
  rw [Function.update_self]

lemma sym_count (occ : Finset (Fin (N + 1))) (i : Fin α) (b : Fin (B i)) :
    (B i : ℝ) * ∑ ω : Om α r K N B, (if reach occ (seq e ω) i ∧ ω.1 i = b then (1 : ℝ) else 0) =
      ∑ ω : Om α r K N B, (if reach occ (seq e ω) i then (1 : ℝ) else 0) := by
  have hpart : ∀ ω : Om α r K N B, (if reach occ (seq e ω) i then (1 : ℝ) else 0) =
      ∑ b' : Fin (B i), (if reach occ (seq e ω) i ∧ ω.1 i = b' then (1 : ℝ) else 0) := by
    intro ω
    by_cases hr : reach occ (seq e ω) i
    · simp [hr]
    · simp [hr]
  simp only [hpart]
  rw [Finset.sum_comm]
  have heq : ∀ b' : Fin (B i),
      ∑ ω : Om α r K N B, (if reach occ (seq e ω) i ∧ ω.1 i = b' then (1 : ℝ) else 0) =
      ∑ ω : Om α r K N B, (if reach occ (seq e ω) i ∧ ω.1 i = b then (1 : ℝ) else 0) := by
    intro b'
    let σ : Om α r K N B ≃ Om α r K N B := Equiv.prodCongr (swp i b b') (Equiv.refl _)
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hR : reach occ (seq e (σ ω)) i ↔ reach occ (seq e ω) i := by
      rw [reach_seq, reach_seq]
      have hc : ∀ i' : Fin α, (i' : ℕ) < i → (σ ω).1 i' = ω.1 i' := by
        intro i' hi'
        exact swp_apply_ne i b b' ω.1 i' (fun h => by subst h; omega)
      constructor
      · intro h i' hi' p; have := h i' hi' p; rwa [hc i' hi'] at this
      · intro h i' hi' p; rw [hc i' hi']; exact h i' hi' p
    have hB : (σ ω).1 i = b' ↔ ω.1 i = b := by
      show swp i b b' ω.1 i = b' ↔ _
      rw [swp_apply_self]
      constructor
      · intro h
        have := congrArg (Equiv.swap b b') h
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
        exact this
      · intro h; rw [h, Equiv.swap_apply_left]
    simp only [hR, hB]
  simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Fnl
end OpenAddr

end

section
set_option autoImplicit false
open Finset Classical
namespace OpenAddr
namespace Fnl
open WCLB

variable {α β r K N : ℕ} {B : Fin α → ℕ} (e : Sl α β r B ≃ Fin (N + 1))
  [Nonempty (Om α r K N B)]

noncomputable def PP : PMF (Sq α β K N) :=
  PMF.map (seq e) (PMF.uniformOfFintype (Om α r K N B))

omit [Nonempty (Om α r K N B)] in
lemma pH_seq (hβ : 0 < β) (l : List (Sq α β K N)) (ω : Om α r K N B) (i : Fin α) (b : Fin (B i)) :
    pH e i b l (seq e ω) ↔ reach (Fun.occG l) (seq e ω) i ∧ ω.1 i = b := by
  unfold pH; rw [inB_seq e hβ]

noncomputable def Zm (i : Fin α) (b : Fin (B i)) (l : List (Sq α β K N)) : ℝ :=
  (1 / 2 : ℝ) ^ cnt (pH e i b) l * ((1 - 1 / (2 * (B i : ℝ)))⁻¹) ^ cnt (pX i) l

lemma Zm_step (hβ : 0 < β) (i : Fin α) (hB : 0 < B i) (b : Fin (B i)) (l : List (Sq α β K N)) :
    ∑ h, ((PP e (K := K)) h).toReal * Zm e i b (l ++ [h]) ≤ Zm e i b l := by
  set q : ℝ := 1 - 1 / (2 * (B i : ℝ)) with hq
  have hBr : (1 : ℝ) ≤ B i := by exact_mod_cast hB
  have hq0 : 0 < q := by
    rw [hq]; have : 1 / (2 * (B i : ℝ)) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith
  have hstep : ∀ h, Zm e i b (l ++ [h]) = Zm e i b l *
      ((if pH e i b l h then (1 / 2 : ℝ) else 1) * (if pX i l h then q⁻¹ else 1)) := by
    intro h
    simp only [Zm, cnt_concat, pow_add]
    split_ifs <;> simp <;> ring
  simp only [hstep]
  rw [show (∑ h, ((PP e (K := K)) h).toReal * (Zm e i b l *
      ((if pH e i b l h then (1 / 2 : ℝ) else 1) * (if pX i l h then q⁻¹ else 1)))) =
      Zm e i b l * ∑ h, ((PP e (K := K)) h).toReal *
      ((if pH e i b l h then (1 / 2 : ℝ) else 1) * (if pX i l h then q⁻¹ else 1)) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ => by ring]
  have hZ0 : 0 ≤ Zm e i b l := by unfold Zm; positivity
  refine (mul_le_mul_of_nonneg_left ?_ hZ0).trans (le_of_eq (mul_one _))
  unfold PP
  rw [Fun.sum_map_uniform]
  rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
  have hsym := sym_count e (K := K) (Fun.occG l) i b
  have hpt : ∀ ω : Om α r K N B,
      (if pH e i b l (seq e ω) then (1 / 2 : ℝ) else 1) * (if pX i l (seq e ω) then q⁻¹ else 1) =
      1 + (q⁻¹ - 1) * (if reach (Fun.occG l) (seq e ω) i then (1 : ℝ) else 0) -
        (q⁻¹ / 2) * (if reach (Fun.occG l) (seq e ω) i ∧ ω.1 i = b then (1 : ℝ) else 0) := by
    intro ω
    rw [pH_seq e hβ]
    unfold pX
    by_cases hr : reach (Fun.occG l) (seq e ω) i
    · by_cases hb : ω.1 i = b
      · simp [hr, hb]; ring
      · simp [hr, hb]
    · simp [hr]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← hsym]
  have : (q⁻¹ - 1) * ((B i : ℝ) * ∑ ω : Om α r K N B,
      (if reach (Fun.occG l) (seq e ω) i ∧ ω.1 i = b then (1 : ℝ) else 0)) -
      q⁻¹ / 2 * ∑ ω : Om α r K N B,
      (if reach (Fun.occG l) (seq e ω) i ∧ ω.1 i = b then (1 : ℝ) else 0) = 0 := by
    have hk : (q⁻¹ - 1) * (B i : ℝ) - q⁻¹ / 2 = 0 := by
      have h2 : (2 * (B i : ℝ) - 1) ≠ 0 := by linarith
      have h3 : q = (2 * (B i : ℝ) - 1) / (2 * (B i : ℝ)) := by rw [hq]; field_simp
      rw [h3, inv_div]; field_simp; ring
    rw [show ∀ s : ℝ, (q⁻¹ - 1) * ((B i : ℝ) * s) - q⁻¹ / 2 * s = ((q⁻¹ - 1) * (B i : ℝ) - q⁻¹ / 2) * s
      by intro s; ring, hk, zero_mul]
  linarith


lemma bucket_prob (hβ : 0 < β) (i : Fin α) (hB : 0 < B i) (b : Fin (B i)) (m x : ℕ)
    (hx : ∀ l : List (Sq α β K N), l.length = m → Supp (PP e (K := K)) l → x ≤ cnt (pX i) l) :
    ev (PP e (K := K)) m (fun l => if cnt (pH e i b) l < β then (1 : ℝ) else 0) [] ≤
      2 ^ β * (1 - 1 / (2 * (B i : ℝ))) ^ x := by
  set q : ℝ := 1 - 1 / (2 * (B i : ℝ)) with hq
  have hBr : (1 : ℝ) ≤ B i := by exact_mod_cast hB
  have hq0 : 0 < q := by
    rw [hq]; have : 1 / (2 * (B i : ℝ)) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith
  have hq1 : q ≤ 1 := by rw [hq]; have : 0 ≤ 1 / (2 * (B i : ℝ)) := by positivity
                         linarith
  have h1 := ev_mono_supp (PP e (K := K)) m (fun l => if cnt (pH e i b) l < β then (1 : ℝ) else 0)
    (fun l => (2 ^ β * q ^ x) * Zm e i b l) [] (by
      intro l hl hs
      simp only [List.nil_append]
      have hZ0 : 0 ≤ Zm e i b l := by unfold Zm; positivity
      split_ifs with hH
      · have hX := hx l hl hs
        unfold Zm
        have e1 : (1 : ℝ) ≤ 2 ^ β * (1 / 2 : ℝ) ^ cnt (pH e i b) l := by
          rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity), one_mul]
          exact pow_le_pow_right₀ (by norm_num) hH.le
        have e2 : (1 : ℝ) ≤ q ^ x * (q⁻¹) ^ cnt (pX i) l := by
          calc (1 : ℝ) = q ^ x * (q⁻¹) ^ x := by rw [inv_pow, mul_inv_cancel₀ (by positivity)]
            _ ≤ q ^ x * (q⁻¹) ^ cnt (pX i) l :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_inv_iff₀.mpr ⟨hq0, hq1⟩) hX)
                (by positivity)
        calc (1 : ℝ) ≤ (2 ^ β * (1 / 2 : ℝ) ^ cnt (pH e i b) l) * (q ^ x * (q⁻¹) ^ cnt (pX i) l) :=
              one_le_mul_of_one_le_of_one_le e1 e2
          _ = _ := by ring
      · positivity)
  refine h1.trans ?_
  rw [ev_smul]
  have h2 := ev_supermart (PP e (K := K)) (Zm e i b) (fun l => Zm_step e hβ i hB b l) m []
  have h3 : Zm e i b ([] : List (Sq α β K N)) = 1 := by simp [Zm]
  rw [h3] at h2
  have : 0 ≤ (2 : ℝ) ^ β * q ^ x := by positivity
  nlinarith

end Fnl
end OpenAddr

end

section
set_option autoImplicit false
open Finset Classical
namespace OpenAddr
namespace Fnl
open WCLB

lemma upre_le (N a : ℕ) (occ : Finset (Fin (N + 1)))
    (hcard : occ.card < (N + 1) - (N + 1) / 2 ^ a) :
    ∑ v : Fin ((N + 1) * 2 ^ a) → Fin (N + 1), ∑ i, Fun.pre occ (Fun.useq ((N + 1) * 2 ^ a) v) i ≤
      (2 ^ a + 1) * ((N + 1 : ℕ) : ℝ) ^ ((N + 1) * 2 ^ a) := by
  set K := (N + 1) * 2 ^ a with hK
  have hc1 : occ.card < N + 1 := lt_of_lt_of_le hcard (Nat.sub_le _ _)
  have hn : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  set ρ := (occ.card : ℝ) / (N + 1) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    rw [hρ, div_lt_one (by positivity)]; exact_mod_cast hc1
  have hmain : ∑ v : Fin K → Fin (N + 1), ∑ i, Fun.pre occ (Fun.useq K v) i ≤
      (∑ i : Fin (K + N + 1), ρ ^ (min (i : ℕ) K)) * ((N + 1 : ℕ) : ℝ) ^ K := by
    calc ∑ v : Fin K → Fin (N + 1), ∑ i, Fun.pre occ (Fun.useq K v) i
        = ∑ i : Fin (K + N + 1), ∑ ω : Fin K → Fin (N + 1),
          (if ∀ j : Fin (K + N + 1), j < i → Fun.useq K ω j ∈ occ then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ ≤ ∑ i : Fin (K + N + 1),
          (occ.card : ℝ) ^ (min (i : ℕ) K) * ((N + 1 : ℕ) : ℝ) ^ (K - min (i : ℕ) K) :=
          Finset.sum_le_sum fun i _ => Fun.count_prefix K occ i
      _ = (∑ i : Fin (K + N + 1), ρ ^ (min (i : ℕ) K)) * ((N + 1 : ℕ) : ℝ) ^ K := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hm : min (i : ℕ) K ≤ K := min_le_right _ _
          rw [hρ, div_pow, show ((N : ℝ) + 1) = ((N + 1 : ℕ) : ℝ) by push_cast; ring]
          rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_assoc, ← pow_add,
            Nat.sub_add_cancel hm]
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (Fun.sum_min_pow K N ρ hρ0 hρ1).trans ?_
  have hr := Fun.num_ratio (N + 1) a _ hcard
  have ht2 := Fun.num_tail N a _ hcard
  push_cast at hr
  have hpos : (0 : ℝ) < N + 1 := by positivity
  have hd : 0 < ((N : ℝ) + 1) - occ.card := by
    have : (occ.card : ℝ) < N + 1 := by exact_mod_cast hc1
    linarith
  have h1 : 1 / (1 - (occ.card : ℝ) / (N + 1)) ≤ 2 ^ a := by
    rw [show 1 - (occ.card : ℝ) / (N + 1) = ((N + 1) - occ.card) / (N + 1) by
      field_simp]
    rw [one_div_div, div_le_iff₀ hd]; linarith
  rw [hρ]
  push_cast at ht2 ⊢
  linarith


variable {α β r K N : ℕ} {B : Fin α → ℕ} (e : Sl α β r B ≃ Fin (N + 1))

lemma lvl_fpf (w : ∀ i, Fin (B i)) (i : Fin α) (p : Fin β) :
    lvl e w (finProdFinEquiv (i, p)) = e (Sum.inl ⟨i, (w i, p)⟩) := by
  simp only [lvl]; rw [Equiv.symm_apply_apply]

lemma fpf_lt {i i' : Fin α} {p p' : Fin β} (h : (i' : ℕ) < i) :
    finProdFinEquiv (i', p') < finProdFinEquiv (i, p) := by
  rw [Fin.lt_def]
  simp only [finProdFinEquiv_apply_val]
  have := p'.2
  have : β * (i' + 1) ≤ β * i := Nat.mul_le_mul_left _ h
  nlinarith

lemma preL_le (occ : Finset (Fin (N + 1))) (ω : Om α r K N B) :
    ∑ k, Fun.pre occ (lvl e ω.1) k ≤
      (β : ℝ) * ∑ i : Fin α, (if reach occ (seq e ω) i then (1 : ℝ) else 0) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have : ∀ p : Fin β, Fun.pre occ (lvl e ω.1) (finProdFinEquiv (i, p)) ≤
      (if reach occ (seq e ω) i then (1 : ℝ) else 0) := by
    intro p
    unfold Fun.pre
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      rw [reach_seq]
      intro i' hi' p'
      have := h1 _ (fpf_lt (p := p) (p' := p') hi')
      rwa [lvl_fpf] at this
    · norm_num
    · exact le_rfl
  refine (Finset.sum_le_sum fun p _ => this p).trans ?_
  simp

lemma allL_le (occ : Finset (Fin (N + 1))) (ω : Om α r K N B) :
    Fun.allOcc occ (lvl e ω.1) ≤ (if reach occ (seq e ω) α then (1 : ℝ) else 0) := by
  unfold Fun.allOcc
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    rw [reach_seq]
    intro i' _ p'
    have := h1 (finProdFinEquiv (i', p'))
    rwa [lvl_fpf] at this
  · norm_num
  · exact le_rfl

lemma cost_pt (occ : Finset (Fin (N + 1))) (ω : Om α r K N B) :
    ((Fun.ff occ (seq e ω) : ℕ) : ℝ) + 1 ≤
      (β : ℝ) * ∑ i : Fin α, (if reach occ (seq e ω) i then (1 : ℝ) else 0) +
      (if reach occ (seq e ω) α then (1 : ℝ) else 0) +
      (if e (Sum.inr ω.2.1) ∈ occ then (1 : ℝ) else 0) *
        ∑ i, Fun.pre occ (Fun.useq K ω.2.2) i := by
  have h1 := Fun.cost_le occ (seq e ω)
  have h2 : (∑ i : Fin (Hl α β K N + 1),
      (if ∀ j : Fin (Hl α β K N + 1), j < i → seq e ω j ∈ occ then (1 : ℝ) else 0)) =
      ∑ i, Fun.pre occ (Fin.append (lvl e ω.1)
        (Fin.append (fun _ : Fin 1 => e (Sum.inr ω.2.1)) (Fun.useq K ω.2.2))) i := rfl
  rw [h2, Fun.sum_pre_append, Fun.sum_pre_append] at h1
  have h3 : ∑ i, Fun.pre occ (fun _ : Fin 1 => e (Sum.inr ω.2.1)) i = 1 := by
    simp [Fun.pre]
  have h4 : Fun.allOcc occ (fun _ : Fin 1 => e (Sum.inr ω.2.1)) =
      (if e (Sum.inr ω.2.1) ∈ occ then (1 : ℝ) else 0) := by
    simp [Fun.allOcc]
  rw [h3, h4] at h1
  have hL := preL_le e occ ω
  have hA := allL_le e occ ω
  have hA0 := Fun.allOcc_nonneg occ (lvl e ω.1)
  have hA1 : Fun.allOcc occ (lvl e ω.1) ≤ 1 := by unfold Fun.allOcc; split_ifs <;> norm_num
  have hU : 0 ≤ ∑ i, Fun.pre occ (Fun.useq K ω.2.2) i :=
    Finset.sum_nonneg fun i _ => Fun.pre_nonneg _ _ _
  have hI0 : 0 ≤ (if e (Sum.inr ω.2.1) ∈ occ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hP0 : 0 ≤ (if e (Sum.inr ω.2.1) ∈ occ then (1 : ℝ) else 0) *
      ∑ i, Fun.pre occ (Fun.useq K ω.2.2) i := mul_nonneg hI0 hU
  nlinarith


lemma cntR_isR (occ : Finset (Fin (N + 1))) :
    (cntR e isR occ : ℝ) = ∑ j : Fin r, (if e (Sum.inr j) ∈ occ then (1 : ℝ) else 0) := by
  unfold cntR
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_sum_type]
  simp [isR]

lemma sum_prod3 {W J V : Type*} [Fintype W] [Fintype J] [Fintype V] (f : J → ℝ) (g : V → ℝ) :
    ∑ ω : W × J × V, f ω.2.1 * g ω.2.2 = (Fintype.card W : ℝ) * ((∑ j, f j) * ∑ v, g v) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp [Fintype.sum_prod_type]

noncomputable def gc (occ : Finset (Fin (N + 1))) (h : Sq α β K N) : ℝ :=
  (β : ℝ) * ∑ i : Fin α, (if reach occ h i then (1 : ℝ) else 0) +
    (if reach occ h α then (1 : ℝ) else 0)

lemma key_bound [Nonempty (Om α r K N B)] (a : ℕ) (hK : K = (N + 1) * 2 ^ a)
    (occ : Finset (Fin (N + 1))) (hcard : occ.card < (N + 1) - (N + 1) / 2 ^ a) :
    ∑ h, ((PP e (K := K)) h).toReal * (((Fun.ff occ h : ℕ) : ℝ) + 1) ≤
      ∑ h, ((PP e (K := K)) h).toReal * gc occ h + (cntR e isR occ / r) * (2 ^ a + 1) := by
  subst hK
  unfold PP
  rw [Fun.sum_map_uniform, Fun.sum_map_uniform]
  have hr : 0 < r := by
    obtain ⟨ω⟩ := ‹Nonempty (Om α r ((N + 1) * 2 ^ a) N B)›
    exact Fin.pos ω.2.1
  have hΩ : (Fintype.card (Om α r ((N + 1) * 2 ^ a) N B) : ℝ) =
      (Fintype.card (∀ i, Fin (B i)) : ℝ) * r * ((N + 1 : ℕ) : ℝ) ^ ((N + 1) * 2 ^ a) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    push_cast; ring
  have hW : (0 : ℝ) < Fintype.card (∀ i, Fin (B i)) := by
    obtain ⟨ω⟩ := ‹Nonempty (Om α r ((N + 1) * 2 ^ a) N B)›
    have : Nonempty (∀ i, Fin (B i)) := ⟨ω.1⟩
    exact_mod_cast Fintype.card_pos
  have hpos : (0 : ℝ) < Fintype.card (Om α r ((N + 1) * 2 ^ a) N B) := by
    exact_mod_cast Fintype.card_pos
  have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ (univ : Finset (Om α r ((N + 1) * 2 ^ a) N B))) =>
    cost_pt e occ ω
  have hprod : ∑ ω : Om α r ((N + 1) * 2 ^ a) N B,
      (if e (Sum.inr ω.2.1) ∈ occ then (1 : ℝ) else 0) *
        ∑ i, Fun.pre occ (Fun.useq ((N + 1) * 2 ^ a) ω.2.2) i =
      (Fintype.card (∀ i, Fin (B i)) : ℝ) * ((cntR e isR occ : ℝ) *
        ∑ v : Fin ((N + 1) * 2 ^ a) → Fin (N + 1),
          ∑ i, Fun.pre occ (Fun.useq ((N + 1) * 2 ^ a) v) i) := by
    rw [cntR_isR]
    exact sum_prod3 (W := ∀ i, Fin (B i)) (J := Fin r) (V := Fin ((N + 1) * 2 ^ a) → Fin (N + 1))
      (fun j => if e (Sum.inr j) ∈ occ then (1 : ℝ) else 0)
      (fun v => ∑ i, Fun.pre occ (Fun.useq ((N + 1) * 2 ^ a) v) i)
  have hU := upre_le N a occ hcard
  have hsplit : ∑ ω : Om α r ((N + 1) * 2 ^ a) N B,
      (((β : ℝ) * ∑ i : Fin α, (if reach occ (seq e ω) i then (1 : ℝ) else 0) +
      (if reach occ (seq e ω) α then (1 : ℝ) else 0)) +
      (if e (Sum.inr ω.2.1) ∈ occ then (1 : ℝ) else 0) *
        ∑ i, Fun.pre occ (Fun.useq ((N + 1) * 2 ^ a) ω.2.2) i) =
      ∑ ω : Om α r ((N + 1) * 2 ^ a) N B,
      ((β : ℝ) * ∑ i : Fin α, (if reach occ (seq e ω) i then (1 : ℝ) else 0) +
      (if reach occ (seq e ω) α then (1 : ℝ) else 0)) +
      (Fintype.card (∀ i, Fin (B i)) : ℝ) * ((cntR e isR occ : ℝ) *
        ∑ v : Fin ((N + 1) * 2 ^ a) → Fin (N + 1),
          ∑ i, Fun.pre occ (Fun.useq ((N + 1) * 2 ^ a) v) i) := by
    rw [Finset.sum_add_distrib, hprod]
  rw [hsplit] at hsum
  rw [div_add' _ _ _ hpos.ne', div_le_div_iff_of_pos_right hpos]
  refine hsum.trans ?_
  simp only [gc]
  refine add_le_add le_rfl ?_
  rw [hΩ]
  have hcR : (0 : ℝ) ≤ cntR e isR occ := by positivity
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  calc (Fintype.card (∀ i, Fin (B i)) : ℝ) * ((cntR e isR occ : ℝ) *
        ∑ v : Fin ((N + 1) * 2 ^ a) → Fin (N + 1),
          ∑ i, Fun.pre occ (Fun.useq ((N + 1) * 2 ^ a) v) i)
      ≤ (Fintype.card (∀ i, Fin (B i)) : ℝ) * ((cntR e isR occ : ℝ) *
        ((2 ^ a + 1) * ((N + 1 : ℕ) : ℝ) ^ ((N + 1) * 2 ^ a))) := by gcongr
    _ = _ := by field_simp

end Fnl
end OpenAddr

end

section
set_option autoImplicit false
open Finset Classical
namespace OpenAddr
namespace Fnl
open WCLB

variable {α β r K N : ℕ} {B : Fin α → ℕ} (e : Sl α β r B ≃ Fin (N + 1))

noncomputable def cntB (i : Fin α) (b : Fin (B i)) (occ : Finset (Fin (N + 1))) : ℕ :=
  (univ.filter fun p : Fin β => e (Sum.inl ⟨i, (b, p)⟩) ∈ occ).card

lemma card_part (occ : Finset (Fin (N + 1))) :
    (occ.card : ℝ) = ∑ i : Fin α, ∑ b : Fin (B i), (cntB e i b occ : ℝ) + cntR e isR occ := by
  have h1 : (occ.card : ℝ) = ∑ s : Sl α β r B, (if e s ∈ occ then (1 : ℝ) else 0) := by
    rw [e.sum_comp (fun x => if x ∈ occ then (1 : ℝ) else 0), Finset.sum_boole]
    simp
  rw [h1, Fintype.sum_sum_type, cntR_isR, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold cntB
  rw [Finset.card_filter]
  push_cast
  rfl

lemma card_region (P : ℕ → Prop) :
    (univ.filter fun s : Sl α β r B =>
      (match s with | Sum.inl s => P (s.1 : ℕ) | Sum.inr _ => False)).card =
      ∑ j : Fin α, if P j then B j * β else 0 := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Finset.sum_const_zero, add_zero, if_false]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h <;> simp [h]

lemma cntR_low (i : ℕ) (occ : Finset (Fin (N + 1))) :
    cntR e (low i) occ ≤ ∑ j : Fin α, if (j : ℕ) < i then B j * β else 0 := by
  refine (cntR_le e _ occ).trans (le_of_eq ?_)
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
  have h0 : ∑ j : Fin r, (if low i (Sum.inr j : Sl α β r B) then (1 : ℕ) else 0) = 0 :=
    Finset.sum_eq_zero (fun j _ => by simp [low])
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (j : ℕ) < i <;> simp [low, h]

lemma cntR_high (i : ℕ) (occ : Finset (Fin (N + 1))) :
    cntR e (high i) occ ≤ ∑ j : Fin α, if i ≤ (j : ℕ) then B j * β else 0 := by
  refine (cntR_le e _ occ).trans (le_of_eq ?_)
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
  have h0 : ∑ j : Fin r, (if high i (Sum.inr j : Sl α β r B) then (1 : ℕ) else 0) = 0 :=
    Finset.sum_eq_zero (fun j _ => by simp [high])
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i ≤ (j : ℕ) <;> simp [high, h]

lemma cntB_mono (i : Fin α) (b : Fin (B i)) (occ occ' : Finset (Fin (N + 1))) (h : occ ⊆ occ') :
    cntB e i b occ ≤ cntB e i b occ' := by
  unfold cntB
  refine Finset.card_le_card fun x => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun h1 => h h1

lemma cntB_insert (i : Fin α) (b : Fin (B i)) (occ : Finset (Fin (N + 1))) (p : Fin β)
    (hp : e (Sum.inl ⟨i, (b, p)⟩) ∉ occ) :
    cntB e i b (insert (e (Sum.inl ⟨i, (b, p)⟩)) occ) = cntB e i b occ + 1 := by
  unfold cntB
  rw [← Finset.card_insert_of_notMem (s := univ.filter fun p : Fin β => e (Sum.inl ⟨i, (b, p)⟩) ∈ occ)
    (a := p) (by simp [hp])]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro (h1 | h1)
    · left
      have := e.injective h1
      simp only [Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at this
      exact this
    · right; exact h1
  · rintro (rfl | h1)
    · left; rfl
    · right; exact h1

lemma cntB_le (i : Fin α) (b : Fin (B i)) (occ : Finset (Fin (N + 1))) : cntB e i b occ ≤ β := by
  unfold cntB
  exact (Finset.card_le_univ _).trans (by simp)

lemma inv2' (i : Fin α) (b : Fin (B i)) : ∀ l : List (Sq α β K N), Good e l → l.length ≤ N + 1 →
    min β (cnt (pH e i b) l) ≤ cntB e i b (Fun.occG l) := by
  refine good_induct e _ (by simp) ?_
  intro l h ω _ hω hc ih
  have hfree := hfree_of e ω _ hc
  rw [cnt_concat, Fun.occG_concat]
  have hmono := cntB_mono e i b _ _
    (Finset.subset_insert (h (Fun.ff (Fun.occG l) h)) (Fun.occG l))
  by_cases hp : pH e i b l h
  · rw [if_pos hp]
    obtain ⟨hr, hb⟩ := hp
    by_cases hfull : ∀ p, lv h i p ∈ Fun.occG l
    · have : cntB e i b (Fun.occG l) = β := by
        unfold cntB
        rw [Finset.filter_true_of_mem (fun p _ => by rw [← hb p]; exact hfull p)]
        simp
      omega
    · push Not at hfull
      obtain ⟨p, hp⟩ := hfull
      obtain ⟨p', hsl⟩ := loc_bkt (Fun.occG l) h (hω ▸ hfree) i p hr hp
      rw [hb p'] at hsl
      have hnot := (Fun.ff_spec (Fun.occG l) h (hω ▸ hfree)).1
      rw [hsl] at hnot ⊢
      rw [cntB_insert e i b _ p' hnot]
      omega
  · rw [if_neg hp]; omega

end Fnl
end OpenAddr

end

section
set_option autoImplicit false
open Finset Classical
namespace OpenAddr
namespace Fnl
open WCLB

variable {α β r K N : ℕ} {B : Fin α → ℕ} (e : Sl α β r B ≃ Fin (N + 1))
  [Nonempty (Om α r K N B)]

noncomputable def Sch : Scheme (N + 1) (Hl α β K N + 1) := Fun.mkScheme (PP e (K := K))

omit [Nonempty (Om α r K N B)] in
lemma occG_app (l e' : List (Sq α β K N)) : Fun.occG l ⊆ Fun.occG (l ++ e') := by
  induction e' using List.reverseRecOn with
  | nil => simp
  | append_singleton e' h ih =>
    rw [← List.append_assoc]; exact ih.trans (occG_mono _ _)

lemma supp_good (l : List (Sq α β K N)) (hs : Supp (PP e (K := K)) l) : Good e l := by
  intro g hg
  have h1 : g ∈ (PP e (K := K)).support := (PMF.mem_support_iff _ _).mpr (hs g hg)
  unfold PP at h1
  rw [PMF.support_map] at h1
  obtain ⟨ω, _, rfl⟩ := h1
  exact ⟨ω, rfl⟩

noncomputable def Qv (m : ℕ) : ℝ :=
  ev (PP e (K := K)) m (fun l => (cntR e isR (Fun.occG l) : ℝ)) []

lemma ev_R_mono (t m : ℕ) (htm : t ≤ m) :
    ev (PP e (K := K)) t (fun l => (cntR e isR (Fun.occG l) : ℝ)) [] ≤ Qv e (K := K) m :=
  ev_time_mono _ _ (fun l e' => by exact_mod_cast cntR_mono e isR _ _ (occG_app l e')) t m htm

lemma gc_le (occ : Finset (Fin (N + 1))) (h : Sq α β K N) :
    gc occ h ≤ (α : ℝ) * β + 1 := by
  unfold gc
  have h1 : ∑ i : Fin α, (if reach occ h i then (1 : ℝ) else 0) ≤ α := by
    calc ∑ i : Fin α, (if reach occ h i then (1 : ℝ) else 0) ≤ ∑ i : Fin α, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
      _ = α := by simp
  have h2 : (if reach occ h α then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have : (β : ℝ) * ∑ i : Fin α, (if reach occ h i then (1 : ℝ) else 0) ≤ β * α :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

lemma expY_le (a : ℕ) (hK : K = (N + 1) * 2 ^ a) (t : ℕ)
    (ht : t < (N + 1) - (N + 1) / 2 ^ a) :
    (Sch e (K := K)).expY t ≤ ev (PP e (K := K)) t (fun l =>
      ∑ h, ((PP e (K := K)) h).toReal * gc (Fun.occG l) h) [] +
      ((2 ^ a + 1) / r) * ev (PP e (K := K)) t (fun l => (cntR e isR (Fun.occG l) : ℝ)) [] := by
  rw [expY_eq, ← ev_smul, ← ev_add]
  refine ev_mono_supp _ t _ _ [] fun l hl _ => ?_
  simp only [List.nil_append]
  have hc : (Fun.occG l).card < (N + 1) - (N + 1) / 2 ^ a :=
    lt_of_le_of_lt (Fun.card_occG l) (hl ▸ ht)
  have := key_bound e a hK (Fun.occG l) hc
  refine le_trans (le_of_eq rfl) (this.trans (le_of_eq ?_))
  congr 1; ring

lemma worst (a : ℕ) (hK : K = (N + 1) * 2 ^ a) (t : ℕ) (ht : t < (N + 1) - (N + 1) / 2 ^ a)
    (hr : 0 < r) :
    (Sch e (K := K)).expY t ≤ (α : ℝ) * β + 1 +
      ((2 ^ a + 1) / r) * Qv e (K := K) ((N + 1) - (N + 1) / 2 ^ a) := by
  refine (expY_le e a hK t ht).trans (add_le_add ?_ ?_)
  · have := ev_mono (PP e (K := K)) t _ (fun _ => (α : ℝ) * β + 1) [] fun l => by
      calc ∑ h, ((PP e (K := K)) h).toReal * gc (Fun.occG l) h
          ≤ ∑ h, ((PP e (K := K)) h).toReal * ((α : ℝ) * β + 1) :=
            Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (gc_le _ _) (p_nonneg _ h)
        _ = (α : ℝ) * β + 1 := by rw [← Finset.sum_mul, sum_p, one_mul]
    rwa [ev_const] at this
  · exact mul_le_mul_of_nonneg_left (ev_R_mono e t _ ht.le) (by positivity)

end Fnl
end OpenAddr

end

section
set_option autoImplicit false
open Finset Classical
namespace OpenAddr
namespace Fnl
open WCLB

variable {α β r K N : ℕ} {B : Fin α → ℕ} (e : Sl α β r B ≃ Fin (N + 1))
  [Nonempty (Om α r K N B)]

lemma Egc_eq (l : List (Sq α β K N)) :
    ∑ h, ((PP e (K := K)) h).toReal * gc (Fun.occG l) h =
      (β : ℝ) * ∑ i : Fin α, ∑ h, ((PP e (K := K)) h).toReal * (if pX i l h then (1 : ℝ) else 0) +
      ∑ h, ((PP e (K := K)) h).toReal * (if pX α l h then (1 : ℝ) else 0) := by
  unfold gc pX
  have : ∀ h, ((PP e (K := K)) h).toReal * ((β : ℝ) * ∑ i : Fin α,
      (if reach (Fun.occG l) h i then (1 : ℝ) else 0) +
      (if reach (Fun.occG l) h α then (1 : ℝ) else 0)) =
      (β : ℝ) * ∑ i : Fin α, ((PP e (K := K)) h).toReal *
        (if reach (Fun.occG l) h i then (1 : ℝ) else 0) +
      ((PP e (K := K)) h).toReal * (if reach (Fun.occG l) h α then (1 : ℝ) else 0) := by
    intro h
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [this, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.mul_sum, Finset.sum_comm]

lemma sum_ev_gc (m : ℕ) :
    ∑ t ∈ range m, ev (PP e (K := K)) t (fun l =>
      ∑ h, ((PP e (K := K)) h).toReal * gc (Fun.occG l) h) [] =
    ev (PP e (K := K)) m (fun l => (β : ℝ) * ∑ i : Fin α, (cnt (pX i) l : ℝ) + cnt (pX α) l) [] := by
  simp only [Egc_eq]
  rw [ev_add, ev_smul, ev_sum]
  simp only [ev_cnt, cnt_nil, Nat.cast_zero, zero_add]
  simp only [ev_add, ev_smul, ev_sum]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]

lemma probR (occ : Finset (Fin (N + 1))) :
    ∑ h, ((PP e (K := K)) h).toReal * (if rpr h ∈ occ then (1 : ℝ) else 0) =
      (cntR e isR occ : ℝ) / r := by
  unfold PP
  rw [Fun.sum_map_uniform]
  simp only [rpr_seq]
  have hr : (0 : ℝ) < r := by
    obtain ⟨ω⟩ := ‹Nonempty (Om α r K N B)›
    exact_mod_cast Fin.pos ω.2.1
  have hW : (0 : ℝ) < Fintype.card (∀ i, Fin (B i)) := by
    obtain ⟨ω⟩ := ‹Nonempty (Om α r K N B)›
    have : Nonempty (∀ i, Fin (B i)) := ⟨ω.1⟩
    exact_mod_cast Fintype.card_pos
  have hV : (0 : ℝ) < Fintype.card (Fin K → Fin (N + 1)) := by exact_mod_cast Fintype.card_pos
  have h1 := sum_prod3 (W := ∀ i, Fin (B i)) (J := Fin r) (V := Fin K → Fin (N + 1))
      (fun j => if e (Sum.inr j) ∈ occ then (1 : ℝ) else 0) (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [h1, ← cntR_isR]
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  field_simp


/-- total size of the suffix arrays -/
def HS (B : Fin α → ℕ) (β : ℕ) : ℕ := ∑ i : Fin α, ∑ j : Fin α, if (i : ℕ) ≤ j then B j * β else 0

omit [Nonempty (Om α r K N B)] in
lemma amort_pt (l : List (Sq α β K N)) (hg : Good e l) (hl : l.length ≤ N + 1) :
    (β : ℝ) * ∑ i : Fin α, (cnt (pX i) l : ℝ) + cnt (pX α) l ≤
      β * (HS B β : ℝ) + (α * β + 1) * ((cntR e isR (Fun.occG l) : ℝ) + cnt (pW α) l) := by
  have h5 : ∀ i : Fin α, (cnt (pX i) l : ℝ) ≤
      ((∑ j : Fin α, if (i : ℕ) ≤ j then B j * β else 0 : ℕ) : ℝ) + cnt (pX α) l := by
    intro i
    have := inv5 e (i : ℕ) l hg hl
    have := cntR_high e (i : ℕ) (Fun.occG l)
    exact_mod_cast (by omega : cnt (pX i) l ≤ (∑ j : Fin α, if (i : ℕ) ≤ j then B j * β else 0) +
      cnt (pX α) l)
  have h3 : (cnt (pX α) l : ℝ) ≤ cntR e isR (Fun.occG l) + cnt (pW α) l := by
    exact_mod_cast inv3 e l hg hl
  have hs : ∑ i : Fin α, (cnt (pX i) l : ℝ) ≤ (HS B β : ℝ) + α * cnt (pX α) l := by
    refine (Finset.sum_le_sum fun i _ => h5 i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]
    simp [HS]
  have hβ0 : (0 : ℝ) ≤ β := by positivity
  have hX0 : (0 : ℝ) ≤ cnt (pX α) l := by positivity
  have e1 := mul_le_mul_of_nonneg_left hs hβ0
  have e2 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ α * β + 1)
  nlinarith

lemma ev_W (m : ℕ) :
    ev (PP e (K := K)) m (fun l => (cnt (pW α) l : ℝ)) [] ≤ m * (Qv e (K := K) m / r) := by
  rw [ev_cnt]
  simp only [cnt_nil, Nat.cast_zero, zero_add]
  have hpt : ∀ x : List (Sq α β K N),
      ∑ h, ((PP e (K := K)) h).toReal * (if pW α x h then (1 : ℝ) else 0) ≤
      (1 / (r : ℝ)) * (cntR e isR (Fun.occG x) : ℝ) := by
    intro x
    calc ∑ h, ((PP e (K := K)) h).toReal * (if pW α x h then (1 : ℝ) else 0)
        ≤ ∑ h, ((PP e (K := K)) h).toReal * (if rpr h ∈ Fun.occG x then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (p_nonneg _ h)
          by_cases hw : pW α x h
          · rw [if_pos hw, if_pos hw.2]
          · rw [if_neg hw]; split_ifs <;> norm_num
      _ = _ := by rw [probR]; ring
  have : ∀ s ∈ range m, ev (PP e (K := K)) s
      (fun x => ∑ h, ((PP e (K := K)) h).toReal * (if pW α x h then (1 : ℝ) else 0)) [] ≤
      Qv e (K := K) m / r := by
    intro s hs
    refine (ev_mono _ s _ _ [] hpt).trans ?_
    rw [ev_smul, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (ev_R_mono e s m (Finset.mem_range.mp hs).le) (by positivity)
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  simp


lemma amort_main (a : ℕ) (hK : K = (N + 1) * 2 ^ a) :
    ∑ t ∈ range ((N + 1) - (N + 1) / 2 ^ a), (Sch e (K := K)).expY t ≤
      β * (HS B β : ℝ) + (α * β + 1) * (Qv e (K := K) ((N + 1) - (N + 1) / 2 ^ a) +
        ((N + 1) - (N + 1) / 2 ^ a : ℕ) * (Qv e (K := K) ((N + 1) - (N + 1) / 2 ^ a) / r)) +
      ((N + 1) - (N + 1) / 2 ^ a : ℕ) * (((2 ^ a + 1) / r) *
        Qv e (K := K) ((N + 1) - (N + 1) / 2 ^ a)) := by
  set m := (N + 1) - (N + 1) / 2 ^ a with hm
  have hmN : m ≤ N + 1 := Nat.sub_le _ _
  have h1 : ∑ t ∈ range m, (Sch e (K := K)).expY t ≤
      ∑ t ∈ range m, ev (PP e (K := K)) t (fun l =>
        ∑ h, ((PP e (K := K)) h).toReal * gc (Fun.occG l) h) [] +
      ∑ t ∈ range m, ((2 ^ a + 1) / r) * Qv e (K := K) m := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => (expY_le e a hK t (Finset.mem_range.mp ht)).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (ev_R_mono e t m (Finset.mem_range.mp ht).le) (by positivity))
  rw [sum_ev_gc, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  refine h1.trans (add_le_add ?_ le_rfl)
  have h2 := ev_mono_supp (PP e (K := K)) m _
    (fun l => β * (HS B β : ℝ) + (α * β + 1) * ((cntR e isR (Fun.occG l) : ℝ) + cnt (pW α) l)) []
    (fun l hl hs => by
      simp only [List.nil_append]
      exact amort_pt e l (supp_good e l hs) (hl ▸ hmN))
  refine h2.trans ?_
  rw [ev_add, ev_const, ev_smul, ev_add]
  have := ev_W e (K := K) m
  have hab : (0 : ℝ) ≤ α * β + 1 := by positivity
  unfold Qv at this ⊢
  nlinarith

end Fnl
end OpenAddr

end

section
set_option autoImplicit false
open Finset Classical
namespace OpenAddr
namespace Fnl
open WCLB

variable {α β r K N : ℕ} {B : Fin α → ℕ} (e : Sl α β r B ≃ Fin (N + 1))
  [Nonempty (Om α r K N B)]

omit [Nonempty (Om α r K N B)] in
lemma Q_pt (m : ℕ) (hm : m ≤ N + 1) (l : List (Sq α β K N)) (hg : Good e l) (hl : l.length = m) :
    (cntR e isR (Fun.occG l) : ℝ) ≤ m - β * ∑ i : Fin α, (B i : ℝ) +
      β * ∑ i : Fin α, ∑ b : Fin (B i), (if cnt (pH e i b) l < β then (1 : ℝ) else 0) := by
  have hc := card_part e (Fun.occG l)
  rw [inv_card e l hg (hl ▸ hm), hl] at hc
  have hb : ∀ i : Fin α, ∀ b : Fin (B i),
      (β : ℝ) - β * (if cnt (pH e i b) l < β then (1 : ℝ) else 0) ≤ cntB e i b (Fun.occG l) := by
    intro i b
    have h2 := inv2' e i b l hg (hl ▸ hm)
    split_ifs with hlt
    · simp
    · have : β ≤ cntB e i b (Fun.occG l) := by omega
      simp only [mul_zero, sub_zero]; exact_mod_cast this
  have hs : ∑ i : Fin α, ∑ b : Fin (B i),
      ((β : ℝ) - β * (if cnt (pH e i b) l < β then (1 : ℝ) else 0)) ≤
      ∑ i : Fin α, ∑ b : Fin (B i), (cntB e i b (Fun.occG l) : ℝ) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => hb i b
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hs
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [Finset.mul_sum] at hs
  have : ∑ i : Fin α, (B i : ℝ) * β = ∑ i : Fin α, (β : ℝ) * B i :=
    Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i : Fin α, (β : ℝ) * ∑ b : Fin (B i), (if cnt (pH e i b) l < β then (1 : ℝ) else 0) =
      ∑ i : Fin α, ∑ b : Fin (B i), (β : ℝ) * (if cnt (pH e i b) l < β then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  linarith

lemma Q_bound (m : ℕ) (hm : m ≤ N + 1) (bd : Fin α → ℝ)
    (hbd : ∀ i (b : Fin (B i)),
      ev (PP e (K := K)) m (fun l => if cnt (pH e i b) l < β then (1 : ℝ) else 0) [] ≤ bd i) :
    Qv e (K := K) m ≤ m - β * ∑ i : Fin α, (B i : ℝ) + β * ∑ i : Fin α, (B i : ℝ) * bd i := by
  have h1 := ev_mono_supp (PP e (K := K)) m (fun l => (cntR e isR (Fun.occG l) : ℝ))
    (fun l => (m : ℝ) - β * ∑ i : Fin α, (B i : ℝ) +
      β * ∑ i : Fin α, ∑ b : Fin (B i), (if cnt (pH e i b) l < β then (1 : ℝ) else 0)) []
    (fun l hl hs => by simpa using Q_pt e m hm l (supp_good e l hs) hl)
  unfold Qv
  refine h1.trans ?_
  rw [ev_add, ev_const, ev_smul, ev_sum]
  simp only [ev_sum]
  have : ∑ i : Fin α, ∑ b : Fin (B i),
      ev (PP e (K := K)) m (fun l => if cnt (pH e i b) l < β then (1 : ℝ) else 0) [] ≤
      ∑ i : Fin α, (B i : ℝ) * bd i := by
    refine Finset.sum_le_sum fun i _ => ?_
    refine (Finset.sum_le_sum fun b _ => hbd i b).trans (le_of_eq ?_)
    simp
  have hβ : (0 : ℝ) ≤ β := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hβ]

lemma bucket_one (m : ℕ) (i : Fin α) (b : Fin (B i)) :
    ev (PP e (K := K)) m (fun l => if cnt (pH e i b) l < β then (1 : ℝ) else 0) [] ≤ 1 := by
  have := ev_mono (PP e (K := K)) m (fun l => if cnt (pH e i b) l < β then (1 : ℝ) else 0)
    (fun _ => 1) [] fun l => by split_ifs <;> norm_num
  rwa [ev_const] at this

lemma bucket_x (hβ : 0 < β) (m : ℕ) (hm : m ≤ N + 1) (i : Fin α) (hB : 0 < B i) (b : Fin (B i)) :
    ev (PP e (K := K)) m (fun l => if cnt (pH e i b) l < β then (1 : ℝ) else 0) [] ≤
      2 ^ β * (1 - 1 / (2 * (B i : ℝ))) ^ (m - ∑ j : Fin α, if (j : ℕ) < i then B j * β else 0) := by
  refine bucket_prob e hβ i hB b m _ fun l hl hs => ?_
  have h1 := inv1 e (i : ℕ) l (supp_good e l hs) (hl ▸ hm)
  have h2 := cntR_low e (i : ℕ) (Fun.occG l)
  omega

end Fnl
end OpenAddr

end

section
set_option autoImplicit false
open Finset
namespace OpenAddr
namespace Fnl

def cc (α i : ℕ) : ℕ := 4 ^ (α - 1 - i) * 3 ^ i
def TT (α i : ℕ) : ℕ := ∑ j ∈ Ico i α, cc α j

lemma TT_eq_aux (α : ℕ) : ∀ k i, i + k + 1 = α → TT α i + 3 * 3 ^ (α - 1) = 4 * cc α i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    subst hi
    simp [TT, cc]
    ring
  | succ k ih =>
    intro i hi
    have h1 := ih (i + 1) (by omega)
    have h2 : TT α i = cc α i + TT α (i + 1) := by
      unfold TT; rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have h3 : cc α i = 4 ^ (k + 1) * 3 ^ i := by unfold cc; congr 2; omega
    have h4 : cc α (i + 1) = 4 ^ k * 3 ^ (i + 1) := by unfold cc; congr 2; omega
    rw [h2]
    rw [h4] at h1
    rw [h3] at h2 ⊢
    have : 4 * (4 ^ k * 3 ^ (i + 1)) = 3 * (4 ^ (k + 1) * 3 ^ i) := by ring
    omega

lemma TT_eq (α i : ℕ) (hi : i < α) : TT α i + 3 * 3 ^ (α - 1) = 4 * cc α i :=
  TT_eq_aux α (α - 1 - i) i (by omega)

lemma pow34 (k : ℕ) (hk : 4 ≤ k) : 3 ^ (k + 1) ≤ 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih => rw [pow_succ, pow_succ 4]; omega

lemma cc_ge (α i : ℕ) (h : i + 5 ≤ α) : 3 * 3 ^ (α - 1) ≤ cc α i := by
  unfold cc
  have := pow34 (α - 1 - i) (by omega)
  calc 3 * 3 ^ (α - 1) = 3 ^ (α - 1 - i + 1) * 3 ^ i := by
        rw [← pow_add, ← pow_succ']; congr 1; omega
    _ ≤ 4 ^ (α - 1 - i) * 3 ^ i := Nat.mul_le_mul_right _ this

lemma TT_ge (α i : ℕ) (h : i + 5 ≤ α) : 3 * cc α i ≤ TT α i := by
  have := TT_eq α i (by omega); have := cc_ge α i h; omega

lemma TT_le (α i : ℕ) (hi : i < α) : TT α i ≤ 4 * cc α i := by
  have := TT_eq α i hi; omega

lemma split_S (α i : ℕ) (hi : i ≤ α) :
    ∑ j ∈ range α, cc α j = ∑ j ∈ range i, cc α j + TT α i := by
  unfold TT; rw [Finset.sum_range_add_sum_Ico _ hi]

end Fnl
end OpenAddr

end

section
set_option autoImplicit false
open Finset
namespace OpenAddr
namespace Fnl

lemma fin_sum_if (α : ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ) :
    ∑ j : Fin α, (if P j then f j else 0) = ∑ j ∈ (range α).filter P, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if P j then f j else 0), Finset.sum_filter]

lemma sum_low (α u β i : ℕ) (hi : i ≤ α) :
    ∑ j : Fin α, (if (j : ℕ) < i then u * cc α j * β else 0) = β * u * ∑ j ∈ range i, cc α j := by
  rw [fin_sum_if α (fun j => j < i) (fun j => u * cc α j * β)]
  have : (range α).filter (fun j => j < i) = range i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma sum_high (α u β i : ℕ) :
    ∑ j : Fin α, (if i ≤ (j : ℕ) then u * cc α j * β else 0) = β * u * TT α i := by
  rw [fin_sum_if α (fun j => i ≤ j) (fun j => u * cc α j * β)]
  have : (range α).filter (fun j => i ≤ j) = Ico i α := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, TT, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma HS_le (α u β : ℕ) :
    HS (fun i : Fin α => u * cc α i) β ≤ 4 * (β * u * ∑ j ∈ range α, cc α j) := by
  unfold HS
  simp only [sum_high]
  rw [Fin.sum_univ_eq_sum_range (fun i => β * u * TT α i), ← Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have := TT_le α i (Finset.mem_range.mp hi)
  calc β * u * TT α i ≤ β * u * (4 * cc α i) := Nat.mul_le_mul_left _ this
    _ = 4 * (β * u * cc α i) := by ring

lemma exp_bd : (4 : ℝ) ≤ Real.exp (3 / 2) := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : (16 : ℝ) ≤ Real.exp 3 := by rw [h3]; nlinarith [sq_nonneg (Real.exp 1)]
  have h5 : Real.exp 3 = Real.exp (3 / 2) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h6 : 0 < Real.exp (3 / 2) := Real.exp_pos _
  nlinarith

lemma good_bd (Bv β x : ℕ) (hB : 1 ≤ Bv) (hx : 3 * β * Bv ≤ x) :
    (2 : ℝ) ^ β * (1 - 1 / (2 * (Bv : ℝ))) ^ x ≤ (1 / 2) ^ β := by
  have hBr : (1 : ℝ) ≤ Bv := by exact_mod_cast hB
  set q : ℝ := 1 - 1 / (2 * (Bv : ℝ)) with hq
  have hq0 : 0 ≤ q := by
    rw [hq]; have : 1 / (2 * (Bv : ℝ)) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith
  have hq1 : q ≤ 1 := by rw [hq]; have : 0 ≤ 1 / (2 * (Bv : ℝ)) := by positivity
                         linarith
  have e1 : q ^ x ≤ q ^ (3 * β * Bv) := pow_le_pow_of_le_one hq0 hq1 hx
  have e2 : q ≤ Real.exp (-(1 / (2 * (Bv : ℝ)))) := by
    have := Real.add_one_le_exp (-(1 / (2 * (Bv : ℝ)))); rw [hq]; linarith
  have e3 : q ^ (3 * β * Bv) ≤ Real.exp (-(3 / 2) * β) := by
    calc q ^ (3 * β * Bv) ≤ Real.exp (-(1 / (2 * (Bv : ℝ)))) ^ (3 * β * Bv) :=
          pow_le_pow_left₀ hq0 e2 _
      _ = Real.exp (-(3 / 2) * β) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have e4 : (2 : ℝ) ^ β * Real.exp (-(3 / 2) * β) ≤ (1 / 2) ^ β := by
    have h1 : Real.exp (-(3 / 2) * β) = (Real.exp (3 / 2) ^ β)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
    rw [h1, one_div_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_bd]) _
  calc (2 : ℝ) ^ β * q ^ x ≤ 2 ^ β * Real.exp (-(3 / 2) * β) :=
        mul_le_mul_of_nonneg_left (e1.trans e3) (by positivity)
    _ ≤ _ := e4

end Fnl
end OpenAddr

end

section
set_option autoImplicit false
open Finset
namespace OpenAddr
namespace Fnl

lemma final_num (a : ℕ) (ha : 1 ≤ a) (m n r Q HS : ℝ) (hm : n ≤ 2 * m) (hr : 0 < r)
    (hQ : Q * 2 ^ (a + 5) ≤ 3 * r) (hrn : r ≤ n) (hQ0 : 0 ≤ Q) (hHS : HS ≤ 4 * m) (hm0 : 0 ≤ m) :
    (((5 * a + 25 : ℕ) : ℝ) * ((2 * a + 6 : ℕ) : ℝ) + 1 + ((2 ^ a + 1) / r) * Q ≤
        64 * ((a : ℝ) + 1) ^ 2) ∧
    (((2 * a + 6 : ℕ) : ℝ) * HS + (((5 * a + 25 : ℕ) : ℝ) * ((2 * a + 6 : ℕ) : ℝ) + 1) *
        (Q + m * (Q / r)) + m * (((2 ^ a + 1) / r) * Q) ≤ 64 * ((a : ℝ) + 1) * m) := by
  have hp : ((a : ℝ) + 1) ≤ 2 ^ a := by
    have := Nat.lt_two_pow_self (n := a)
    have : (a : ℝ) + 1 ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast this
    simpa using this
  set p : ℝ := 2 ^ a with hpdef
  have hp2 : (2 : ℝ) ^ (a + 5) = 32 * p := by rw [pow_add]; norm_num [hpdef]; ring
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set x := Q / r with hx
  have hx0 : 0 ≤ x := div_nonneg hQ0 hr.le
  have hxb : x * (32 * p) ≤ 3 := by
    rw [hx, div_mul_eq_mul_div, div_le_iff₀ hr, ← hp2]; exact hQ
  have hQx : Q = x * r := by rw [hx]; field_simp
  have e1 : ((2 ^ a + 1) / r) * Q = (p + 1) * x := by
    rw [hx, hpdef]; field_simp
  have e1b : (p + 1) * x ≤ 1 := by nlinarith
  push_cast
  constructor
  · rw [e1]; nlinarith
  · rw [e1]
    have hQn : Q ≤ x * n := by rw [hQx]; exact mul_le_mul_of_nonneg_left hrn hx0
    have hQm : Q ≤ 2 * x * m := by nlinarith
    have hA : (0 : ℝ) ≤ (5 * a + 25) * (2 * a + 6) + 1 := by positivity
    have h3 : ((5 * (a : ℝ) + 25) * (2 * a + 6) + 1) * (Q + m * x) ≤
        ((5 * (a : ℝ) + 25) * (2 * a + 6) + 1) * (3 * x * m) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hA
    have h4 : 3 * x * ((5 * (a : ℝ) + 25) * (2 * a + 6) + 1) * (32 * p) ≤
        9 * ((5 * (a : ℝ) + 25) * (2 * a + 6) + 1) := by nlinarith
    have h5 : 3 * x * ((5 * (a : ℝ) + 25) * (2 * a + 6) + 1) ≤ 56 * a + 39 := by
      have h6 : 9 * ((5 * (a : ℝ) + 25) * (2 * a + 6) + 1) ≤ (56 * a + 39) * (32 * p) := by
        nlinarith
      have hp0 : 0 < 32 * p := by positivity
      nlinarith
    have h7 : (2 * (a : ℝ) + 6) * HS ≤ (2 * a + 6) * (4 * m) :=
      mul_le_mul_of_nonneg_left hHS (by positivity)
    have h8 : m * ((p + 1) * x) ≤ m := by nlinarith
    nlinarith


lemma nat1 (a : ℕ) : (2 * a + 6) * 4 ^ (5 * a + 25) * 2 ^ (2 * a + 6) ≤ 2 ^ (64 * a + 64) := by
  have h1 : 2 * a + 6 ≤ 2 ^ (a + 3) := by
    have := Nat.lt_two_pow_self (n := a + 2)
    rw [pow_succ]; omega
  have h2 : (4 : ℕ) ^ (5 * a + 25) = 2 ^ (10 * a + 50) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
  rw [h2]
  calc (2 * a + 6) * 2 ^ (10 * a + 50) * 2 ^ (2 * a + 6)
      ≤ 2 ^ (a + 3) * 2 ^ (10 * a + 50) * 2 ^ (2 * a + 6) := by gcongr
    _ = 2 ^ (13 * a + 59) := by ring
    _ ≤ 2 ^ (64 * a + 64) := by
        apply Nat.pow_le_pow_right (by norm_num); omega

lemma nat2 (a : ℕ) : 256 * 3 ^ (5 * a + 21) * 2 ^ (2 * a + 6) ≤ 4 ^ (5 * a + 24) := by
  have k1 : 3 ^ (5 * a + 21) ≤ 2 ^ (8 * a + 34) := by
    rw [pow_add, pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) a) (by norm_num)
  have k2 : (4 : ℕ) ^ (5 * a + 24) = 2 ^ 8 * 2 ^ (8 * a + 34) * 2 ^ (2 * a + 6) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
  rw [k2]
  calc 256 * 3 ^ (5 * a + 21) * 2 ^ (2 * a + 6) ≤ 256 * 2 ^ (8 * a + 34) * 2 ^ (2 * a + 6) := by
        gcongr
    _ = _ := by norm_num

end Fnl
end OpenAddr

end

section
set_option autoImplicit false
open Finset
namespace OpenAddr
namespace Fnl
open WCLB

lemma card_Sl (α β r : ℕ) (u : ℕ) :
    Fintype.card (Sl α β r (fun i : Fin α => u * cc α i)) = β * u * ∑ j ∈ range α, cc α j + r := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => u * cc α i * β), Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

lemma Qv_nonneg {α β r K N : ℕ} {B : Fin α → ℕ} (e : Sl α β r B ≃ Fin (N + 1))
    [Nonempty (Om α r K N B)] (m : ℕ) : 0 ≤ Qv e (K := K) m := by
  have := ev_mono (PP e (K := K)) m (fun _ => (0 : ℝ))
    (fun l => (cntR e isR (Fun.occG l) : ℝ)) [] fun l => by positivity
  rwa [ev_const] at this

lemma S_bounds (α : ℕ) (hα : 1 ≤ α) :
    4 ^ (α - 1) ≤ ∑ j ∈ range α, cc α j ∧ ∑ j ∈ range α, cc α j ≤ 4 ^ α := by
  constructor
  · have := Finset.single_le_sum (f := cc α) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (show 0 < α by omega))
    simpa [cc] using this
  · rw [split_S α 0 (Nat.zero_le _)]
    have := TT_le α 0 (by omega)
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    refine this.trans (le_of_eq ?_)
    simp only [cc, Nat.sub_zero, pow_zero, mul_one]
    rw [← pow_succ']; congr 1; omega


lemma hpt_lem (α β u i : ℕ) :
    ((u * cc α i : ℕ) : ℝ) * (if i + 5 ≤ α then (1 / 2 : ℝ) ^ β else 1) ≤
      ((u * cc α i : ℕ) : ℝ) * (1 / 2) ^ β +
      ((if α - 4 ≤ i then u * cc α i * 1 else 0 : ℕ) : ℝ) := by
  have h0' : (0 : ℝ) ≤ ((u * cc α i : ℕ) : ℝ) * (1 / 2) ^ β := by positivity
  by_cases h1 : i + 5 ≤ α
  · rw [if_pos h1]
    have : (0 : ℝ) ≤ ((if α - 4 ≤ i then u * cc α i * 1 else 0 : ℕ) : ℝ) := by positivity
    linarith
  · rw [if_neg h1, if_pos (by omega)]
    push_cast at h0' ⊢; linarith

lemma sum2_lem (α β u : ℕ) (hα : 4 ≤ α) :
    ∑ i : Fin α, ((u * cc α i : ℕ) : ℝ) * (if (i : ℕ) + 5 ≤ α then (1 / 2 : ℝ) ^ β else 1) ≤
      ((u * ∑ j ∈ range α, cc α j : ℕ) : ℝ) * (1 / 2) ^ β +
      ((u * (256 * 3 ^ (α - 4)) : ℕ) : ℝ) := by
  have hsumB : ∑ i : Fin α, ((u * cc α i : ℕ) : ℝ) = ((u * ∑ j ∈ range α, cc α j : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => u * cc α i), ← Finset.mul_sum]
  refine (Finset.sum_le_sum fun (i : Fin α) _ => hpt_lem α β u i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsumB, ← Nat.cast_sum, sum_high α u 1 (α - 4)]
  have h1 := TT_le α (α - 4) (by omega)
  have h2 : cc α (α - 4) = 64 * 3 ^ (α - 4) := by
    unfold cc; rw [show α - 1 - (α - 4) = 3 by omega]; norm_num
  have h3 : 1 * u * TT α (α - 4) ≤ u * (256 * 3 ^ (α - 4)) := by
    rw [one_mul]; apply Nat.mul_le_mul_left; omega
  have : ((1 * u * TT α (α - 4) : ℕ) : ℝ) ≤ ((u * (256 * 3 ^ (α - 4)) : ℕ) : ℝ) := by
    exact_mod_cast h3
  linarith

lemma combine_real (Q m b BS US UT N1 x y : ℝ) (hb : 0 ≤ b) (hy : 0 < y) (hxy : x * y = 1)
    (hQ : Q ≤ m - b * US + b * (US * x + UT)) (hm : m - b * US ≤ BS)
    (h1 : BS * y ≤ N1) (h2 : b * US ≤ N1) (h3 : b * UT * y ≤ N1) : Q * y ≤ 3 * N1 := by
  have : Q * y ≤ (BS + b * US * x + b * UT) * y := by
    apply mul_le_mul_of_nonneg_right _ hy.le; nlinarith
  have e : (BS + b * US * x + b * UT) * y = BS * y + b * US * (x * y) + b * UT * y := by ring
  rw [e, hxy] at this
  linarith

/-- The Q-estimate: `Q * 2^(2a+6) ≤ 3 (N+1)`. -/
lemma Q_est (N a α β : ℕ) (hα : α = 5 * a + 25) (hβ : β = 2 * a + 6)
    (hn : 2 ^ (64 * a + 64) ≤ N + 1) (m u r : ℕ)
    (hm : m = (N + 1) - (N + 1) / 2 ^ a)
    (hu : u = m / (β * ∑ j ∈ range α, cc α j))
    (hu1 : 1 ≤ u)
    (e : Sl α β r (fun i => u * cc α i) ≃ Fin (N + 1))
    [Nonempty (Om α r ((N + 1) * 2 ^ a) N (fun i => u * cc α i))] :
    Qv e (K := (N + 1) * 2 ^ a) m * 2 ^ (2 * a + 6) ≤ 3 * ((N + 1 : ℕ) : ℝ) := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ range α, cc α j := ⟨_, rfl⟩
  rw [← hS] at hu
  have hSb := S_bounds α (by omega)
  rw [← hS] at hSb
  have hmN : m ≤ N + 1 := hm ▸ Nat.sub_le _ _
  have hβ0 : 0 < β := by omega
  -- β S 2^(2a+6) ≤ N+1
  have hβS : β * S * 2 ^ (2 * a + 6) ≤ N + 1 := by
    have h1 := nat1 a
    rw [← hα] at h1
    calc β * S * 2 ^ (2 * a + 6) ≤ β * 4 ^ α * 2 ^ (2 * a + 6) := by gcongr; exact hSb.2
      _ ≤ _ := by rw [hβ]; exact h1.trans hn
  have huS : u * (β * S) ≤ m := hu ▸ Nat.div_mul_le_self m (β * S)
  have hβSpos : 0 < β * S := Nat.mul_pos hβ0 (lt_of_lt_of_le (by positivity) hSb.1)
  have hu2 : m < (β * S) * (u + 1) := hu ▸ Nat.lt_mul_div_succ m hβSpos
  -- tail
  have htail : β * u * (256 * 3 ^ (α - 4)) * 2 ^ (2 * a + 6) ≤ N + 1 := by
    have h2 := nat2 a
    rw [show 5 * a + 21 = α - 4 by omega, show 5 * a + 24 = α - 1 by omega] at h2
    calc β * u * (256 * 3 ^ (α - 4)) * 2 ^ (2 * a + 6) = β * u * (256 * 3 ^ (α - 4) * 2 ^ (2 * a + 6)) := by ring
      _ ≤ β * u * 4 ^ (α - 1) := Nat.mul_le_mul_left _ h2
      _ ≤ β * u * S := Nat.mul_le_mul_left _ hSb.1
      _ ≤ N + 1 := by nlinarith
  -- per-level bounds
  set bd : Fin α → ℝ := fun i => if (i : ℕ) + 5 ≤ α then (1 / 2 : ℝ) ^ β else 1 with hbd
  have hB : ∀ i : Fin α, 0 < u * cc α i := fun i => Nat.mul_pos hu1 (by unfold cc; positivity)
  have hlev : ∀ (i : Fin α) (b : Fin (u * cc α i)),
      ev (PP e (K := (N + 1) * 2 ^ a)) m
        (fun l => if cnt (pH e i b) l < β then (1 : ℝ) else 0) [] ≤ bd i := by
    intro i b
    simp only [hbd]
    split_ifs with hgood
    · refine (bucket_x e hβ0 m hmN i (hB i) b).trans (good_bd _ β _ (hB i) ?_)
      have hlow := sum_low α u β i (by omega)
      rw [hlow]
      have hsp := split_S α i (by omega)
      rw [← hS] at hsp
      have hT := TT_ge α i hgood
      have k1 : β * u * (3 * cc α i) ≤ β * u * TT α i := Nat.mul_le_mul_left _ hT
      have k2 : u * (β * S) = β * u * ∑ j ∈ range i, cc α j + β * u * TT α i := by
        rw [hsp]; ring
      have k3 : 3 * β * (u * cc α i) = β * u * (3 * cc α i) := by ring
      omega
    · exact bucket_one e m i b
  have hQb := Q_bound e m hmN bd hlev
  have hsum2 := sum2_lem α β u (by omega)
  rw [← hS] at hsum2
  have hsumB : ∑ i : Fin α, ((u * cc α i : ℕ) : ℝ) = ((u * S : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => u * cc α i), ← Finset.mul_sum, hS]
  rw [hsumB] at hQb
  rw [← hβ]
  rw [← hβ] at hβS htail
  refine combine_real _ m β (β * S) ((u * S : ℕ) : ℝ) ((u * (256 * 3 ^ (α - 4)) : ℕ) : ℝ)
    ((N + 1 : ℕ) : ℝ) ((1 / 2) ^ β) (2 ^ β) (by positivity) (by positivity)
    (by rw [← mul_pow]; norm_num) (hQb.trans ?_) ?_ ?_ ?_ ?_
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum2 (by positivity))
  · have : m ≤ β * S * u + β * S := by
      calc m ≤ β * S * (u + 1) := hu2.le
        _ = β * S * u + β * S := by ring
    have : (m : ℝ) ≤ β * S * u + β * S := by exact_mod_cast this
    push_cast; linarith
  · exact_mod_cast hβS
  · have : β * (u * S) ≤ N + 1 := by
      calc β * (u * S) = u * (β * S) := by ring
        _ ≤ m := huS
        _ ≤ N + 1 := hmN
    exact_mod_cast this
  · have : β * (u * (256 * 3 ^ (α - 4))) * 2 ^ β ≤ N + 1 := by
      calc β * (u * (256 * 3 ^ (α - 4))) * 2 ^ β = β * u * (256 * 3 ^ (α - 4)) * 2 ^ β := by ring
        _ ≤ _ := htail
    exact_mod_cast this

end Fnl
end OpenAddr

end

section
set_option autoImplicit false
open Finset
namespace OpenAddr
namespace Fnl
open WCLB

theorem funnel_main (N a : ℕ) (ha : 1 ≤ a) (hn : 2 ^ (64 * a + 64) ≤ N + 1) :
    ∃ (H : ℕ) (S : Scheme (N + 1) H), S.Valid (numIns (N + 1) a) ∧ S.Greedy ∧
      ∑ t ∈ Finset.range (numIns (N + 1) a), S.expY t ≤ 64 * ((a : ℝ) + 1) * numIns (N + 1) a ∧
      ∀ t < numIns (N + 1) a, S.expY t ≤ 64 * ((a : ℝ) + 1) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = (N + 1) - (N + 1) / 2 ^ a := ⟨_, rfl⟩
  have hmI : numIns (N + 1) a = m := hm.symm
  rw [hmI]
  obtain ⟨α, hα⟩ : ∃ α, α = 5 * a + 25 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = 2 * a + 6 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ range α, cc α j := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = m / (β * S) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (N + 1) - β * u * S := ⟨_, rfl⟩
  have hSb := S_bounds α (by omega)
  rw [← hS] at hSb
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hmN : m ≤ N + 1 := hm ▸ Nat.sub_le _ _
  have hm2 : N + 1 ≤ 2 * m := by
    have h1 : (N + 1) / 2 ^ a ≤ (N + 1) / 2 := Nat.div_le_div_left h2a (by norm_num)
    have h2 := Nat.div_mul_le_self (N + 1) 2
    omega
  have hβ0 : 0 < β := by omega
  have hβS : β * S * 2 ^ (2 * a + 6) ≤ N + 1 := by
    have h1 := nat1 a
    rw [← hα] at h1
    calc β * S * 2 ^ (2 * a + 6) ≤ β * 4 ^ α * 2 ^ (2 * a + 6) := by gcongr; exact hSb.2
      _ ≤ _ := by rw [hβ]; exact h1.trans hn
  have hβSm : β * S ≤ m := by
    have : β * S * 2 ≤ β * S * 2 ^ (2 * a + 6) := Nat.mul_le_mul_left _ (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * a + 6) := Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have hβSpos : 0 < β * S := Nat.mul_pos hβ0 (lt_of_lt_of_le (by positivity) hSb.1)
  have hu1 : 1 ≤ u := hu ▸ Nat.div_pos hβSm hβSpos
  have huS : u * (β * S) ≤ m := hu ▸ Nat.div_mul_le_self m (β * S)
  have huS' : β * u * S ≤ m := by
    calc β * u * S = u * (β * S) := by ring
      _ ≤ m := huS
  -- r
  have hr1 : (N + 1) / 2 ^ a ≤ r := by omega
  have hdiv1 : 1 ≤ (N + 1) / 2 ^ a := by
    apply Nat.div_pos _ (by positivity)
    calc 2 ^ a ≤ 2 ^ (64 * a + 64) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ N + 1 := hn
  have hr0 : 0 < r := by omega
  have hr2 : N + 1 ≤ 2 ^ (a + 1) * r := by
    have h1 := Nat.lt_mul_div_succ (N + 1) (show 0 < 2 ^ a by positivity)
    have h2 : 2 ^ a ≤ 2 ^ a * ((N + 1) / 2 ^ a) := Nat.le_mul_of_pos_right _ hdiv1
    have h3 : 2 ^ a * ((N + 1) / 2 ^ a) ≤ 2 ^ a * r := Nat.mul_le_mul_left _ hr1
    rw [pow_succ]
    nlinarith
  have hcard : Fintype.card (Sl α β r (fun i : Fin α => u * cc α i)) = N + 1 := by
    rw [card_Sl, ← hS]; omega
  obtain ⟨e⟩ : Nonempty (Sl α β r (fun i : Fin α => u * cc α i) ≃ Fin (N + 1)) :=
    ⟨Fintype.equivFinOfCardEq hcard⟩
  have hcpos : ∀ i : Fin α, 0 < u * cc α i := fun i => Nat.mul_pos hu1 (by unfold cc; positivity)
  haveI : Nonempty (Om α r ((N + 1) * 2 ^ a) N (fun i => u * cc α i)) :=
    ⟨(fun i => ⟨0, hcpos i⟩, ⟨0, hr0⟩, fun _ => 0)⟩
  have hQ := Q_est N a α β hα hβ hn m u r hm (hS ▸ hu) hu1 e
  have hQ2 : Qv e (K := (N + 1) * 2 ^ a) m * 2 ^ (a + 5) ≤ 3 * r := by
    have h1 : (3 * ((N + 1 : ℕ) : ℝ)) ≤ 3 * (2 ^ (a + 1) * r) := by
      have : ((N + 1 : ℕ) : ℝ) ≤ 2 ^ (a + 1) * r := by exact_mod_cast hr2
      linarith
    have h2 : (2 : ℝ) ^ (2 * a + 6) = 2 ^ (a + 1) * 2 ^ (a + 5) := by ring
    rw [h2] at hQ
    have h3 : (0 : ℝ) < 2 ^ (a + 1) := by positivity
    have h4 : 2 ^ (a + 1) * (Qv e (K := (N + 1) * 2 ^ a) m * 2 ^ (a + 5)) ≤ 2 ^ (a + 1) * (3 * r) :=
      calc 2 ^ (a + 1) * (Qv e (K := (N + 1) * 2 ^ a) m * 2 ^ (a + 5))
          = Qv e (K := (N + 1) * 2 ^ a) m * (2 ^ (a + 1) * 2 ^ (a + 5)) := by ring
        _ ≤ _ := hQ
        _ ≤ 3 * (2 ^ (a + 1) * r) := h1
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 h3
  have hHS : (HS (fun i : Fin α => u * cc α i) β : ℝ) ≤ 4 * m := by
    have h1 := HS_le α u β
    rw [← hS] at h1
    have : HS (fun i : Fin α => u * cc α i) β ≤ 4 * m := h1.trans (by omega)
    exact_mod_cast this
  have fn := final_num a ha m (N + 1 : ℕ) r (Qv e (K := (N + 1) * 2 ^ a) m)
    (HS (fun i : Fin α => u * cc α i) β) (by exact_mod_cast hm2) (by exact_mod_cast hr0) hQ2
    (by exact_mod_cast (show r ≤ N + 1 by omega)) (Qv_nonneg e m) hHS (by positivity)
  rw [← hα, ← hβ] at fn
  refine ⟨Hl α β ((N + 1) * 2 ^ a) N + 1, Sch e (K := (N + 1) * 2 ^ a), ?_, Fun.greedy _, ?_, ?_⟩
  · refine Fun.valid _ m hmN fun h hh x => ?_
    have hs : h ∈ (PP e (K := (N + 1) * 2 ^ a)).support := (PMF.mem_support_iff _ _).mpr hh
    unfold PP at hs
    rw [PMF.support_map] at hs
    obtain ⟨ω, _, rfl⟩ := hs
    exact seq_surj e ω x
  · have := amort_main e (K := (N + 1) * 2 ^ a) a rfl
    rw [← hm] at this
    exact this.trans fn.2
  · intro t ht
    have := worst e (K := (N + 1) * 2 ^ a) a rfl t (hm ▸ ht) hr0
    rw [← hm] at this
    exact this.trans fn.1

end Fnl
end OpenAddr

end


open OpenAddr in
theorem solution (n : ℕ) (hn : 2 ^ 4160 ≤ n) :
    ∃ (H : ℕ) (S : Scheme n H), S.Valid (numIns n 64) ∧ S.Greedy ∧
      ∀ t < numIns n 64, S.expY t ≤ 2 ^ 64 / 2 ^ 40 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by
    have : 1 ≤ 2 ^ 4160 := Nat.one_le_two_pow
    omega⟩
  obtain ⟨H, S, hv, hg, _, hw⟩ := OpenAddr.Fnl.funnel_main N 64 (by norm_num) (by norm_num; exact hn)
  refine ⟨H, S, hv, hg, fun t ht => (hw t ht).trans ?_⟩
  norm_num
