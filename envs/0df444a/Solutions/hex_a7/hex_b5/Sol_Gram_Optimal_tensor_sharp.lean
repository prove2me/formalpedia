-- Prove2me | solution 1 for Gram.Optimal.tensor_sharp
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T08:45:22.078475+00:00
-- url     : https://prove2.me/submissions/eb5df2eb-a13c-411b-bbdb-0345dd8b5074

import Mathlib
import Definitions.hex_52.hex_4d.Def_GramFrameFiniteModel
set_option autoImplicit false
open Gram
open Finset

namespace GtsAux
variable {I : Type} [Fintype I] [DecidableEq I]

def sgn (a : Bool) : ℝ := if a then 1 else -1

theorem sgn_sq (a : Bool) : sgn a * sgn a = 1 := by cases a <;> simp [sgn]

theorem signsum (m m' : I) :
    ∑ σ : I → Bool, sgn (σ m) * sgn (σ m') =
      if m = m' then (Fintype.card (I → Bool) : ℝ) else 0 := by
  by_cases h : m = m'
  · subst h; simp [sgn_sq]
  · rw [if_neg h]
    let f : (I → Bool) → (I → Bool) := fun σ => Function.update σ m (!σ m)
    have hf : Function.Involutive f := by
      intro σ; funext x
      by_cases hx : x = m
      · subst hx; simp [f]
      · simp [f, hx]
    let e := hf.toPerm f
    have h1 : ∑ σ : I → Bool, sgn (σ m) * sgn (σ m') =
        ∑ σ : I → Bool, sgn (e σ m) * sgn (e σ m') :=
      (Equiv.sum_comp e (fun σ => sgn (σ m) * sgn (σ m'))).symm
    have h2 : ∀ σ : I → Bool, sgn (e σ m) * sgn (e σ m') = - (sgn (σ m) * sgn (σ m')) := by
      intro σ
      have a1 : e σ m = !σ m := by simp [e, f]
      have a2 : e σ m' = σ m' := by
        simp [e, f, Function.update_of_ne (Ne.symm h)]
      rw [a1, a2]; cases σ m <;> cases σ m' <;> simp [sgn]
    simp_rw [h2] at h1
    rw [Finset.sum_neg_distrib] at h1
    linarith

theorem sq_avg (a : I → ℝ) :
    ∑ σ : I → Bool, (∑ m, sgn (σ m) * a m) ^ 2 =
      (Fintype.card (I → Bool) : ℝ) * ∑ m, a m ^ 2 := by
  have : ∀ σ : I → Bool, (∑ m, sgn (σ m) * a m) ^ 2 =
      ∑ m, ∑ m', (sgn (σ m) * sgn (σ m')) * (a m * a m') := by
    intro σ
    rw [pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by ring
  simp_rw [this]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (I → Bool))) (t := (Finset.univ : Finset I))]
  have h3 : ∀ m m' : I, ∑ σ : I → Bool, (sgn (σ m) * sgn (σ m')) * (a m * a m') =
      (if m = m' then (Fintype.card (I → Bool) : ℝ) else 0) * (a m * a m') := by
    intro m m'
    rw [← Finset.sum_mul, signsum]
  simp_rw [h3]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single m]
  · simp; ring
  · intro m' _ hm'; simp [Ne.symm hm']
  · simp

abbrev LawT (I : Type) := (I → Bool) × Bool

noncomputable def lawQ (I : Type) [Fintype I] [DecidableEq I] : LawT I → ℝ :=
  fun _ => 1 / (Fintype.card (LawT I) : ℝ)

noncomputable def lawY (c : Bool → I → ℝ) : LawT I → I → ℝ :=
  fun t m => sgn (t.1 m) * Real.sqrt (c t.2 m)

theorem card_LT : (Fintype.card (LawT I) : ℝ) = 2 * (Fintype.card (I → Bool) : ℝ) := by
  simp [LawT, Fintype.card_prod]; ring

theorem cardK_pos : (0 : ℝ) < (Fintype.card (I → Bool) : ℝ) := by
  have : 0 < Fintype.card (I → Bool) := Fintype.card_pos
  exact_mod_cast this

theorem law_fits (l : I → ℝ) (c : Bool → I → ℝ) (hc0 : ∀ e m, 0 ≤ c e m)
    (hc : ∀ m, c true m + c false m = 2 * l m) :
    Fits l (lawQ I) (lawY c) := by
  have hK := cardK_pos (I := I)
  refine ⟨fun _ => ?_, ?_, ?_⟩
  · unfold lawQ; rw [card_LT]; positivity
  · unfold lawQ; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_LT]; field_simp
  · intro x
    unfold form dot rad lawQ lawY
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have : ∀ e : Bool, ∑ σ : I → Bool,
        1 / (Fintype.card (LawT I) : ℝ) * (∑ m, sgn (σ m) * Real.sqrt (c e m) * x m) ^ 2 =
        (1 / 2) * ∑ m, c e m * x m ^ 2 := by
      intro e
      rw [← Finset.mul_sum]
      have := sq_avg (fun m => Real.sqrt (c e m) * x m)
      have e2 : ∀ σ : I → Bool, (∑ m, sgn (σ m) * Real.sqrt (c e m) * x m) ^ 2 =
          (∑ m, sgn (σ m) * (Real.sqrt (c e m) * x m)) ^ 2 := by
        intro σ; congr 1; exact Finset.sum_congr rfl fun m _ => by ring
      simp_rw [e2]; rw [this, card_LT]
      have e3 : ∀ m, (Real.sqrt (c e m) * x m) ^ 2 = c e m * x m ^ 2 := by
        intro m; rw [mul_pow, Real.sq_sqrt (hc0 e m)]
      simp_rw [e3]; field_simp
    simp only [Fintype.sum_bool, this]
    rw [← mul_add, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have := hc m; nlinarith [this]

theorem sgn_sq' (a : Bool) : sgn a ^ 2 = 1 := by rw [pow_two]; exact sgn_sq a

theorem law_rad (b : I → ℝ) (c : Bool → I → ℝ) (hc0 : ∀ e m, 0 ≤ c e m)
    (hb : ∀ e, ∑ m, b m * c e m = 1) (t : LawT I) : rad b (lawY c t) = 1 := by
  unfold rad lawY
  rw [← hb t.2]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_pow, sgn_sq' , Real.sq_sqrt (hc0 _ m)]; ring

theorem law_moment (c : Bool → I → ℝ) (hc0 : ∀ e m, 0 ≤ c e m) (k : ℕ) (m : I) :
    moment (2 * k) (lawQ I) (lawY c) (fun _ => m) = (c true m ^ k + c false m ^ k) / 2 := by
  have hK := cardK_pos (I := I)
  have hpr : ∀ t : LawT I, feature (lawY c t) (fun _ : Fin (2 * k) => m) =
      (sgn (t.1 m) * Real.sqrt (c t.2 m)) ^ (2 * k) := by
    intro t; unfold feature lawY; rw [Finset.prod_const]; simp
  unfold moment
  simp_rw [hpr]
  unfold lawQ
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have : ∀ e : Bool, ∑ σ : I → Bool,
      1 / (Fintype.card (LawT I) : ℝ) * (sgn (σ m) * Real.sqrt (c e m)) ^ (2 * k) =
      (1 / 2) * c e m ^ k := by
    intro e
    have : ∀ σ : I → Bool, (sgn (σ m) * Real.sqrt (c e m)) ^ (2 * k) = c e m ^ k := by
      intro σ
      rw [pow_mul, mul_pow, sgn_sq', Real.sq_sqrt (hc0 e m), one_mul]
    simp_rw [this]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_LT]; field_simp
  simp only [Fintype.sum_bool, this]; ring

theorem strict_conv (k : ℕ) (hk : 2 ≤ k) (a e : ℝ) (he : e ≠ 0) (h1 : 0 ≤ a - e) (h2 : 0 ≤ a + e) :
    a ^ k < ((a + e) ^ k + (a - e) ^ k) / 2 := by
  have := (strictConvexOn_pow hk).2 (Set.mem_Ici.2 h2) (Set.mem_Ici.2 h1)
    (by intro h; apply he; linarith) (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num)
  simp only [smul_eq_mul] at this
  have e1 : 1 / 2 * (a + e) + 1 / 2 * (a - e) = a := by ring
  rw [e1] at this
  linarith

omit [DecidableEq I] in
theorem l_nonneg {l : I → ℝ} {S : Type} [Fintype S] {p : S → ℝ} {X : S → I → ℝ}
    [DecidableEq I] (h : Fits l p X) (x : I) : 0 ≤ l x := by
  obtain ⟨hp, _, hf⟩ := h
  have := hf (Pi.single x 1)
  have e1 : rad l (Pi.single x 1) = l x := by
    unfold rad
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [Pi.single_apply, hy]
    · simp
  rw [← e1, ← this]
  unfold form
  exact Finset.sum_nonneg fun s _ => mul_nonneg (hp s) (sq_nonneg _)

theorem exists_dir {l b : I → ℝ} {i j : I} (hne : i ≠ j) (hi : 0 < l i) (hj : 0 < l j)
    (hl : ∀ x, 0 ≤ l x) :
    ∃ d : I → ℝ, ∃ m : I, ∃ t : ℝ, ∑ x, b x * d x = 0 ∧ d m ≠ 0 ∧ 0 < t ∧
      ∀ x, t * |d x| ≤ l x := by
  obtain ⟨α, β, hab, hnz⟩ : ∃ α β : ℝ, α * b i + β * b j = 0 ∧ (α ≠ 0 ∨ β ≠ 0) := by
    by_cases h : b i = 0 ∧ b j = 0
    · exact ⟨1, 0, by simp [h.1], Or.inl one_ne_zero⟩
    · refine ⟨b j, -b i, by ring, ?_⟩
      by_contra hh
      push_neg at hh
      exact h ⟨by simpa using hh.2, hh.1⟩
  let d : I → ℝ := fun x => if x = i then α else if x = j then β else 0
  have hdi : d i = α := by simp [d]
  have hdj : d j = β := by simp [d, Ne.symm hne]
  have hsum : ∑ x, b x * d x = 0 := by
    rw [Finset.sum_eq_add i j hne]
    · rw [hdi, hdj]; linarith
    · intro x _ hx; simp [d, hx.1, hx.2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have hM : 0 < |α| + |β| + 1 := by positivity
  set M := |α| + |β| + 1 with hMdef
  have hmin : 0 < min (l i) (l j) := lt_min hi hj
  refine ⟨d, if α ≠ 0 then i else j, min (l i) (l j) / M, hsum, ?_, by positivity, ?_⟩
  · by_cases ha : α ≠ 0
    · simp [ha, hdi]
    · simp only [ha, if_false]; rw [hdj]; push_neg at ha; tauto
  · have htM : min (l i) (l j) / M * M = min (l i) (l j) := by field_simp
    have ht0 : 0 ≤ min (l i) (l j) / M := by positivity
    intro x
    by_cases hxi : x = i
    · subst hxi; rw [hdi]
      calc _ ≤ min (l x) (l j) / M * M := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg β]) ht0
        _ ≤ _ := by rw [htM]; exact min_le_left _ _
    · by_cases hxj : x = j
      · subst hxj; rw [hdj]
        calc _ ≤ min (l i) (l x) / M * M := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg α]) ht0
          _ ≤ _ := by rw [htM]; exact min_le_right _ _
      · simp [d, hxi, hxj, hl x]

end GtsAux

namespace GtsMain
open GtsAux
variable {I S : Type} [Fintype I] [Fintype S] {k : ℕ} {l b : I → ℝ}
    {p : S → ℝ} {X : S → I → ℝ} {L : ℝ}

theorem law_eq [DecidableEq I] (hk : 2 ≤ k) (h : Optimal k l b L p X) (C : ℝ) (hC : 1 < C)
    (H : ∀ (T : Type) [Fintype T] (q : T → ℝ) (Y : T → I → ℝ), Fits l q Y →
      C * gap (2*k) q Y p X ≤ energy (2*k) q Y - L)
    (c : Bool → I → ℝ) (hc0 : ∀ e m, 0 ≤ c e m)
    (hc : ∀ m, c true m + c false m = 2 * l m) (hb : ∀ e, ∑ m, b m * c e m = 1) (m : I) :
    (c true m ^ k + c false m ^ k) / 2 = moment (2 * k) p X (fun _ => m) := by
  obtain ⟨_, _, _, _, _, hall⟩ := h
  have hfit := law_fits l c hc0 hc
  obtain ⟨_, _, h3, _⟩ := hall (LawT I) (lawQ I) (lawY c) hfit
  have hz : ∑ s, lawQ I s * (rad b (lawY c s) ^ k - 1 - k * (rad b (lawY c s) - 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    rw [law_rad b c hc0 hb s]; simp
  rw [hz] at h3
  have hH := H (LawT I) (lawQ I) (lawY c) hfit
  have hg0 : 0 ≤ gap (2*k) (lawQ I) (lawY c) p X :=
    Finset.sum_nonneg fun f _ => sq_nonneg _
  have hg : gap (2*k) (lawQ I) (lawY c) p X = 0 := by
    nlinarith
  unfold gap at hg
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun f _ => sq_nonneg _)).1 hg
    (fun _ => m) (Finset.mem_univ _)
  have h4 : moment (2*k) (lawQ I) (lawY c) (fun _ => m) = moment (2*k) p X (fun _ => m) := by
    nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  rw [← h4, law_moment c hc0 k m]

theorem main (hk : 2 ≤ k) (h : Optimal k l b L p X)
    {i j : I} (hne : i ≠ j) (hi : 0 < l i) (hj : 0 < l j) (C : ℝ) :
    (∀ (T : Type) [Fintype T] (q : T → ℝ) (Y : T → I → ℝ), Fits l q Y →
      C * gap (2*k) q Y p X ≤ energy (2*k) q Y - L) ↔ C ≤ 1 := by
  classical
  constructor
  · intro H
    by_contra hC
    push_neg at hC
    obtain ⟨hb0, hdot, cert, hfit, hE, hall⟩ := h
    have hh : Optimal k l b L p X := ⟨hb0, hdot, cert, hfit, hE, hall⟩
    have hl : ∀ x, 0 ≤ l x := fun x => l_nonneg hfit x
    obtain ⟨d, m, t, hd0, hdm, ht, htd⟩ := exists_dir (b := b) hne hi hj hl
    have hdot' : ∑ x, b x * l x = 1 := by
      rw [← hdot]; unfold dot; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    let c0 : Bool → I → ℝ := fun _ x => l x
    let c1 : Bool → I → ℝ := fun e x => l x + (if e then t else -t) * d x
    have e0 := law_eq hk hh C hC H c0 (fun _ x => hl x) (fun x => by simp [c0]; ring)
      (fun _ => hdot') m
    have e1 := law_eq hk hh C hC H c1
      (fun e x => by
        have := htd x
        have h5 := abs_le.1 (show |t * d x| ≤ l x by rw [abs_mul, abs_of_pos ht]; exact this)
        cases e <;> simp [c1] <;> nlinarith [h5.1, h5.2])
      (fun x => by simp [c1]; ring)
      (fun e => by
        have : ∑ x, b x * c1 e x = ∑ x, b x * l x + (if e then t else -t) * ∑ x, b x * d x := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => by simp only [c1]; ring
        rw [this, hd0, hdot']; ring)
      m
    have e0' : (l m ^ k + l m ^ k) / 2 = moment (2 * k) p X (fun _ => m) := e0
    have e1' : ((l m + t * d m) ^ k + (l m - t * d m) ^ k) / 2 =
        moment (2 * k) p X (fun _ => m) := by
      have e2 : c1 true m = l m + t * d m := by simp [c1]
      have e3 : c1 false m = l m - t * d m := by simp [c1, sub_eq_add_neg]
      rw [← e2, ← e3]; exact e1
    have hsc := strict_conv k hk (l m) (t * d m) (mul_ne_zero ht.ne' hdm)
      (by have := abs_le.1 (show |t * d m| ≤ l m by rw [abs_mul, abs_of_pos ht]; exact htd m); linarith)
      (by have := abs_le.1 (show |t * d m| ≤ l m by rw [abs_mul, abs_of_pos ht]; exact htd m); linarith)
    linarith
  · intro hC T _ q Y hfit
    obtain ⟨hb0, hdot, cert, hfit0, hE, hall⟩ := h
    obtain ⟨hL, _, _, hgap⟩ := hall T q Y hfit
    have hg0 : 0 ≤ gap (2*k) q Y p X := Finset.sum_nonneg fun f _ => sq_nonneg _
    have hLpos := cert.positive
    have hq := fun s => (hfit.1 s)
    have hs : 0 ≤ ∑ s, q s * (rad b (Y s) - 1) ^ 2 :=
      Finset.sum_nonneg fun s _ => mul_nonneg (hq s) (sq_nonneg _)
    have hk' : (0:ℝ) ≤ (k:ℝ) - 1 := by
      have : (2:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have : 0 ≤ 2 * L * ((k:ℝ) - 1) * ∑ s, q s * (rad b (Y s) - 1) ^ 2 := by positivity
    nlinarith

end GtsMain

theorem solution {I S : Type} [Fintype I] [Fintype S] {k : ℕ} {l b : I → ℝ}
    {p : S → ℝ} {X : S → I → ℝ} {L : ℝ}
    (hk : 2 ≤ k) (h : Gram.Optimal k l b L p X)
    {i j : I} (hne : i ≠ j) (hi : 0 < l i) (hj : 0 < l j) (C : ℝ) :
    (∀ (T : Type) [Fintype T] (q : T → ℝ) (Y : T → I → ℝ), Gram.Fits l q Y →
      C * Gram.gap (2*k) q Y p X ≤ Gram.energy (2*k) q Y - L) ↔ C ≤ 1 :=
  GtsMain.main hk h hne hi hj C
