-- Prove2me | solution 1 for SFTvsICL.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:46:21.151155+00:00
-- url     : https://prove2.me/submissions/3ff1838c-f06d-44a0-b78c-a6bf5a01d886

import Mathlib
import Definitions.hex_bc.hex_84.Def_SFTvsICL_Model41

namespace SFTvsICL

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Exist

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Demand `R_a Ñ` of an action. -/
def dem (RI RS : ℝ) (x : Action) : ℝ := rates RI RS x.1 * (x.2 : ℝ)

/-- Cost at per-unit price `H`. -/
noncomputable def cst (E : Θ → Alg → ℝ≥0 → EReal) (RI RS : ℝ) (t : Θ) (x : Action) (H : ℝ) :
    EReal := E t x.1 x.2 + ((dem RI RS x * H : ℝ) : EReal)

/-- Best responses at per-unit price `H`. -/
def BRH (E : Θ → Alg → ℝ≥0 → EReal) (RI RS : ℝ) (t : Θ) (H : ℝ) : Set Action :=
  {x | ∀ y, cst E RI RS t x H ≤ cst E RI RS t y H}

/-- Regularity of an error function on a set of types. -/
structure Good (E : Θ → Alg → ℝ≥0 → EReal) (S : Set Θ) (M : ℝ) : Prop where
  nonneg : ∀ t ∈ S, ∀ a N, 0 ≤ E t a N
  cont : ∀ t ∈ S, ∀ a, Continuous (E t a)
  icl0 : ∀ t ∈ S, E t .ICL 0 ≤ (M : EReal)
  meas : ∀ a, Measurable (fun q : Θ × ℝ≥0 => E q.1 a q.2)

variable {E : Θ → Alg → ℝ≥0 → EReal} {S : Set Θ} {M RI RS : ℝ}

lemma rates_pos (hRI : 0 < RI) (hRS : 0 < RS) (a : Alg) : 0 < rates RI RS a := by
  cases a <;> simpa [rates]

lemma dem_nonneg (hRI : 0 < RI) (hRS : 0 < RS) (x : Action) : 0 ≤ dem RI RS x :=
  mul_nonneg (rates_pos hRI hRS x.1).le x.2.2

lemma cst_cont (hE : Good E S M) {t : Θ} (ht : t ∈ S) (a : Alg) (H : ℝ) :
    Continuous (fun N : ℝ≥0 => cst E RI RS t (a, N) H) := by
  have h1 := hE.cont t ht a
  have h2 : Continuous (fun N : ℝ≥0 => ((dem RI RS (a, N) * H : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (by unfold dem; fun_prop)
  refine continuous_iff_continuousAt.2 fun N => ?_
  have := EReal.continuousAt_add (p := (E t a N, ((dem RI RS (a, N) * H : ℝ) : EReal)))
    (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  have hp : ContinuousAt (fun N : ℝ≥0 => (E t a N, ((dem RI RS (a, N) * H : ℝ) : EReal))) N :=
    (h1.prodMk h2).continuousAt
  exact this.comp (f := fun N : ℝ≥0 => (E t a N, ((dem RI RS (a, N) * H : ℝ) : EReal))) hp

lemma cst_ICL0 (hE : Good E S M) {t : Θ} (ht : t ∈ S) (H : ℝ) :
    cst E RI RS t (Alg.ICL, 0) H ≤ (M : EReal) := by
  simp only [cst, dem, NNReal.coe_zero, mul_zero, zero_mul, EReal.coe_zero, add_zero]
  exact hE.icl0 t ht

lemma M_nonneg (hE : Good E S M) {t : Θ} (ht : t ∈ S) : 0 ≤ M := by
  have := (hE.nonneg t ht .ICL 0).trans (hE.icl0 t ht)
  exact_mod_cast this

/-- The cost dominates `D·H`. -/
lemma dem_le_cst (hE : Good E S M) {t : Θ} (ht : t ∈ S) (x : Action) (H : ℝ) :
    ((dem RI RS x * H : ℝ) : EReal) ≤ cst E RI RS t x H := by
  unfold cst
  calc ((dem RI RS x * H : ℝ) : EReal) = 0 + ((dem RI RS x * H : ℝ) : EReal) := by rw [zero_add]
    _ ≤ _ := by gcongr; exact hE.nonneg t ht x.1 x.2

/-- Best responses have demand at most `M/H`. -/
lemma BRH_dem_le (hE : Good E S M) {t : Θ} (ht : t ∈ S) {H : ℝ} {x : Action}
    (hx : x ∈ BRH E RI RS t H) : dem RI RS x * H ≤ M := by
  have h1 := (dem_le_cst hE ht x H).trans ((hx (Alg.ICL, 0)).trans (cst_ICL0 hE ht H))
  exact_mod_cast h1

/-- Costs of best responses are finite. -/
lemma BRH_cst_real (hE : Good E S M) {t : Θ} (ht : t ∈ S) {H : ℝ} {x : Action}
    (hx : x ∈ BRH E RI RS t H) : ∃ e : ℝ, cst E RI RS t x H = (e : EReal) ∧ e ≤ M := by
  have h1 := (hx (Alg.ICL, 0)).trans (cst_ICL0 hE ht H)
  have hne : cst E RI RS t x H ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) h1
  have hnb : cst E RI RS t x H ≠ ⊥ := by
    intro h; have := dem_le_cst hE ht x H (RI := RI) (RS := RS); rw [h] at this
    exact EReal.coe_ne_bot _ (le_bot_iff.1 this)
  refine ⟨(cst E RI RS t x H).toReal, (EReal.coe_toReal hne hnb).symm, ?_⟩
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne hnb]; exact h1

/-- Errors of best responses are finite. -/
lemma BRH_err_real (hE : Good E S M) {t : Θ} (ht : t ∈ S) {H : ℝ} {x : Action}
    (hx : x ∈ BRH E RI RS t H) : ∃ e : ℝ, E t x.1 x.2 = (e : EReal) := by
  obtain ⟨c, hc, -⟩ := BRH_cst_real hE ht hx
  have hne : E t x.1 x.2 ≠ ⊤ := by
    intro h; simp only [cst, h, EReal.top_add_coe] at hc; exact EReal.coe_ne_top _ hc.symm
  have hnb : E t x.1 x.2 ≠ ⊥ := fun h => by
    have := hE.nonneg t ht x.1 x.2; rw [h] at this; exact absurd this (by simp)
  exact ⟨_, (EReal.coe_toReal hne hnb).symm⟩

/-- Minimization over a compact interval of sample sizes. -/
lemma attain_Icc (hE : Good E S M) {t : Θ} (ht : t ∈ S) (a : Alg) (H : ℝ) (lo hi : ℝ≥0)
    (hlh : lo ≤ hi) : ∃ N0 ∈ Icc lo hi, ∀ N ∈ Icc lo hi,
      cst E RI RS t (a, N0) H ≤ cst E RI RS t (a, N) H := by
  obtain ⟨N0, hN0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hlh)
    (cst_cont hE ht a H (RI := RI) (RS := RS)).continuousOn
  exact ⟨N0, hN0, fun N hN => hmin hN⟩

/-- Best responses exist. -/
lemma BRH_nonempty (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) {t : Θ} (ht : t ∈ S)
    {H : ℝ} (hH : 0 < H) : (BRH E RI RS t H).Nonempty := by
  have hM := M_nonneg hE ht
  -- bound on relevant sample sizes
  set B : ℝ≥0 := Real.toNNReal ((M + 1) / (H * min RI RS)) with hB
  have hmin : 0 < min RI RS := lt_min hRI hRS
  obtain ⟨NI, hNI, hI⟩ := attain_Icc hE ht Alg.ICL H 0 B (bot_le) (RI := RI) (RS := RS)
  obtain ⟨NS, hNS, hS⟩ := attain_Icc hE ht Alg.SFT H 0 B (bot_le) (RI := RI) (RS := RS)
  -- outside `[0, B]`, the cost exceeds `M`
  have hout : ∀ x : Action, B < x.2 → (M : EReal) < cst E RI RS t x H := by
    intro x hx
    refine lt_of_lt_of_le ?_ (dem_le_cst hE ht x H)
    rw [EReal.coe_lt_coe_iff]
    have h1 : (M + 1) / (H * min RI RS) < x.2 := by
      have := (Real.le_coe_toNNReal ((M + 1) / (H * min RI RS))).trans_lt (show (B : ℝ) < x.2 from hx)
      exact this
    have h2 : min RI RS ≤ rates RI RS x.1 := by
      cases x.1 <;> simp [rates]
    rw [div_lt_iff₀ (mul_pos hH hmin)] at h1
    unfold dem
    nlinarith [x.2.2, mul_le_mul_of_nonneg_left h2 (x.2.2 : (0:ℝ) ≤ x.2)]
  -- choose the better of the two
  have key : ∀ x0 : Action, x0 ∈ ({(Alg.ICL, NI), (Alg.SFT, NS)} : Set Action) →
      (∀ y : Action, y ∈ ({(Alg.ICL, NI), (Alg.SFT, NS)} : Set Action) →
        cst E RI RS t x0 H ≤ cst E RI RS t y H) → x0 ∈ BRH E RI RS t H := by
    intro x0 hx0 hbest y
    obtain ⟨b, N⟩ := y
    by_cases hN : N ≤ B
    · cases b with
      | ICL => exact (hbest _ (by simp)).trans (hI N ⟨bot_le, hN⟩)
      | SFT => exact (hbest _ (by simp)).trans (hS N ⟨bot_le, hN⟩)
    · push_neg at hN
      have h1 := hout (b, N) hN
      have h2 : cst E RI RS t x0 H ≤ (M : EReal) :=
        (hbest _ (by simp)).trans ((hI 0 ⟨le_rfl, bot_le⟩).trans (cst_ICL0 hE ht H))
      exact h2.trans h1.le
  rcases le_total (cst E RI RS t (Alg.ICL, NI) H) (cst E RI RS t (Alg.SFT, NS) H) with h | h
  · refine ⟨_, key (Alg.ICL, NI) (by simp) ?_⟩
    intro y hy; rcases hy with rfl | rfl
    · exact le_rfl
    · exact h
  · refine ⟨_, key (Alg.SFT, NS) (by simp) ?_⟩
    intro y hy; rcases hy with rfl | rfl
    · exact h
    · exact le_rfl

/-! ### Density of rational sample sizes -/

/-- If `f` is continuous and `N = c(N)` for a continuous `c : ℝ → ℝ≥0`, the infimum of `f` over
`c(ℚ)` is at most `f N`. -/
lemma iInf_rat_le (f : ℝ≥0 → EReal) (hf : Continuous f) (c : ℝ → ℝ≥0) (hc : Continuous c)
    (N : ℝ≥0) (hN : c N = N) : ⨅ r : ℚ, f (c r) ≤ f N := by
  set m : EReal := ⨅ r : ℚ, f (c r)
  have hcl : IsClosed {N' : ℝ≥0 | m ≤ f N'} := isClosed_le continuous_const hf
  have hsub : range (fun r : ℚ => c r) ⊆ {N' : ℝ≥0 | m ≤ f N'} := by
    rintro _ ⟨r, rfl⟩; exact iInf_le (fun r : ℚ => f (c (r : ℝ))) r
  have h1 : closure (range (fun r : ℚ => c r)) ⊆ {N' : ℝ≥0 | m ≤ f N'} :=
    closure_minimal hsub hcl
  have h2 : c '' closure (range (Rat.cast : ℚ → ℝ)) ⊆ closure (c '' range (Rat.cast : ℚ → ℝ)) :=
    image_closure_subset_closure_image hc
  rw [Rat.denseRange_cast.closure_range, image_univ] at h2
  have h3 : c '' range (Rat.cast : ℚ → ℝ) = range (fun r : ℚ => c r) := by
    ext y; simp
  rw [h3] at h2
  have : N ∈ range c := ⟨N, hN⟩
  exact h1 (h2 this)

variable (E RI RS) in
/-- Rational-grid infimum of the cost (all actions). -/
noncomputable def PhiQ (H : ℝ) (t : Θ) : EReal :=
  (⨅ r : ℚ, cst E RI RS t (Alg.ICL, Real.toNNReal r) H) ⊓
    (⨅ r : ℚ, cst E RI RS t (Alg.SFT, Real.toNNReal r) H)

variable (E RI RS) in
/-- Rational-grid infimum of the cost of `a` over `Ñ ≤ q`. -/
noncomputable def lowInf (H : ℝ) (a : Alg) (q : ℝ≥0) (t : Θ) : EReal :=
  ⨅ r : ℚ, cst E RI RS t (a, Real.toNNReal (min (q : ℝ) r)) H

variable (E RI RS) in
/-- Rational-grid infimum of the cost of `a` over `Ñ ≥ q`. -/
noncomputable def highInf (H : ℝ) (a : Alg) (q : ℝ≥0) (t : Θ) : EReal :=
  ⨅ r : ℚ, cst E RI RS t (a, Real.toNNReal (max (q : ℝ) r)) H

lemma PhiQ_le (hE : Good E S M) {t : Θ} (ht : t ∈ S) (H : ℝ) (x : Action) :
    PhiQ E RI RS H t ≤ cst E RI RS t x H := by
  obtain ⟨a, N⟩ := x
  have h := iInf_rat_le _ (cst_cont hE ht a H (RI := RI) (RS := RS)) Real.toNNReal
    continuous_real_toNNReal N (by simp)
  cases a with
  | ICL => exact inf_le_left.trans h
  | SFT => exact inf_le_right.trans h

lemma PhiQ_eq (hE : Good E S M) {t : Θ} (ht : t ∈ S) {H : ℝ} {x : Action}
    (hx : x ∈ BRH E RI RS t H) : PhiQ E RI RS H t = cst E RI RS t x H :=
  le_antisymm (PhiQ_le hE ht H x) (le_inf (le_iInf fun r => hx _) (le_iInf fun r => hx _))

lemma mem_BRH_iff (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) {t : Θ} (ht : t ∈ S)
    {H : ℝ} (hH : 0 < H) (x : Action) :
    x ∈ BRH E RI RS t H ↔ cst E RI RS t x H ≤ PhiQ E RI RS H t := by
  obtain ⟨y, hy⟩ := BRH_nonempty hE hRI hRS ht hH (RI := RI) (RS := RS)
  constructor
  · intro hx; rw [PhiQ_eq hE ht hx]
  · intro hle z; exact hle.trans (PhiQ_le hE ht H z)

lemma low_iff (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) {t : Θ} (ht : t ∈ S) {H : ℝ}
    (hH : 0 < H) (a : Alg) (q : ℝ≥0) :
    (∃ N ≤ q, (a, N) ∈ BRH E RI RS t H) ↔ lowInf E RI RS H a q t ≤ PhiQ E RI RS H t := by
  constructor
  · rintro ⟨N, hNq, hN⟩
    rw [PhiQ_eq hE ht hN]
    apply iInf_rat_le _ (cst_cont hE ht a H) (fun r => Real.toNNReal (min (q : ℝ) r))
      (by fun_prop) N
    simp [min_eq_right (show (N : ℝ) ≤ q from hNq)]
  · intro hle
    obtain ⟨N0, hN0, hmin⟩ := attain_Icc hE ht a H 0 q bot_le (RI := RI) (RS := RS)
    refine ⟨N0, hN0.2, (mem_BRH_iff hE hRI hRS ht hH _).2 (le_trans ?_ hle)⟩
    apply le_iInf; intro r
    apply hmin
    constructor
    · exact bot_le
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal']; exact max_le (min_le_left _ _) q.2

lemma high_iff (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) {t : Θ} (ht : t ∈ S) {H : ℝ}
    (hH : 0 < H) (a : Alg) (q : ℝ≥0) :
    (∃ N ≥ q, (a, N) ∈ BRH E RI RS t H) ↔ highInf E RI RS H a q t ≤ PhiQ E RI RS H t := by
  constructor
  · rintro ⟨N, hNq, hN⟩
    rw [PhiQ_eq hE ht hN]
    apply iInf_rat_le _ (cst_cont hE ht a H) (fun r => Real.toNNReal (max (q : ℝ) r))
      (by fun_prop) N
    simp [max_eq_right (show (q : ℝ) ≤ N from hNq)]
  · intro hle
    have hM := M_nonneg hE ht
    have hra := rates_pos hRI hRS a
    set B : ℝ≥0 := max q (Real.toNNReal ((M + 1) / (H * rates RI RS a))) with hB
    obtain ⟨N0, hN0, hmin⟩ := attain_Icc hE ht a H q B (le_max_left _ _) (RI := RI) (RS := RS)
    have hPhiM : PhiQ E RI RS H t ≤ (M : EReal) :=
      (PhiQ_le hE ht H (Alg.ICL, 0)).trans (cst_ICL0 hE ht H)
    have hbig : ∀ N : ℝ≥0, B < N → ((M + 1 : ℝ) : EReal) ≤ cst E RI RS t (a, N) H := by
      intro N hN
      refine le_trans ?_ (dem_le_cst hE ht (a, N) H)
      rw [EReal.coe_le_coe_iff]
      have h1 : (M + 1) / (H * rates RI RS a) < N := by
        have := (Real.le_coe_toNNReal ((M + 1) / (H * rates RI RS a))).trans_lt
          (show ((Real.toNNReal ((M + 1) / (H * rates RI RS a)) : ℝ≥0) : ℝ) < N from
            lt_of_le_of_lt (NNReal.coe_le_coe.2 (le_max_right _ _)) hN)
        exact this
      rw [div_lt_iff₀ (mul_pos hH hra)] at h1
      unfold dem; simp only; nlinarith
    have hkey : min (cst E RI RS t (a, N0) H) ((M + 1 : ℝ) : EReal) ≤ highInf E RI RS H a q t := by
      apply le_iInf; intro r
      set N' := Real.toNNReal (max (q : ℝ) r)
      have hqN : q ≤ N' := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal']; exact le_max_of_le_left (le_max_left _ _)
      by_cases hNB : N' ≤ B
      · exact min_le_of_left_le (hmin N' ⟨hqN, hNB⟩)
      · push_neg at hNB; exact min_le_of_right_le (hbig N' hNB)
    have h2 : min (cst E RI RS t (a, N0) H) ((M + 1 : ℝ) : EReal) ≤ (M : EReal) :=
      hkey.trans (hle.trans hPhiM)
    have h3 : cst E RI RS t (a, N0) H ≤ PhiQ E RI RS H t := by
      rcases min_cases (cst E RI RS t (a, N0) H) ((M + 1 : ℝ) : EReal) with h | h
      · rw [h.1] at hkey; exact hkey.trans hle
      · exfalso; rw [h.1, EReal.coe_le_coe_iff] at h2; linarith
    exact ⟨N0, hN0.1, (mem_BRH_iff hE hRI hRS ht hH _).2 h3⟩

/-! ### Measurability -/

lemma meas_cst (hE : Good E S M) (H : ℝ) (a : Alg) (N : ℝ≥0) :
    Measurable (fun t => cst E RI RS t (a, N) H) := by
  unfold cst
  have h1 : Measurable (fun t => E t a N) :=
    (hE.meas a).comp (measurable_id.prodMk measurable_const)
  exact h1.add measurable_const

lemma meas_PhiQ (hE : Good E S M) (H : ℝ) : Measurable (PhiQ E RI RS H) := by
  unfold PhiQ
  exact (Measurable.iInf fun r => meas_cst hE H _ _).inf (Measurable.iInf fun r => meas_cst hE H _ _)

lemma meas_lowInf (hE : Good E S M) (H : ℝ) (a : Alg) (q : ℝ≥0) :
    Measurable (lowInf E RI RS H a q) :=
  Measurable.iInf fun r => meas_cst hE H _ _

lemma meas_highInf (hE : Good E S M) (H : ℝ) (a : Alg) (q : ℝ≥0) :
    Measurable (highInf E RI RS H a q) :=
  Measurable.iInf fun r => meas_cst hE H _ _

/-! ### Extremal best-response selections -/

variable (E RI RS) in
/-- Sample sizes `Ñ` with `(a, Ñ)` a best response. -/
def Bset (H : ℝ) (a : Alg) (t : Θ) : Set ℝ≥0 := {N | (a, N) ∈ BRH E RI RS t H}

open Classical in
variable (E RI RS S) in
noncomputable def Nlo (H : ℝ) (a : Alg) (t : Θ) : ℝ≥0 :=
  if t ∈ S then sInf (Bset E RI RS H a t) else 0

open Classical in
variable (E RI RS S) in
noncomputable def Nhi (H : ℝ) (a : Alg) (t : Θ) : ℝ≥0 :=
  if t ∈ S then sSup (Bset E RI RS H a t) else 0

lemma Bset_closed (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) {t : Θ} (ht : t ∈ S) {H : ℝ}
    (hH : 0 < H) (a : Alg) : IsClosed (Bset E RI RS H a t) := by
  have : Bset E RI RS H a t = {N | cst E RI RS t (a, N) H ≤ PhiQ E RI RS H t} := by
    ext N; exact mem_BRH_iff hE hRI hRS ht hH _
  rw [this]; exact isClosed_le (cst_cont hE ht a H) continuous_const

lemma Bset_bdd (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) {t : Θ} (ht : t ∈ S) {H : ℝ}
    (hH : 0 < H) (a : Alg) : BddAbove (Bset E RI RS H a t) := by
  refine ⟨Real.toNNReal (M / (H * rates RI RS a)), fun N hN => ?_⟩
  have h1 := BRH_dem_le hE ht hN
  have hra := rates_pos hRI hRS a
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg (M_nonneg hE ht) (by positivity)),
    le_div_iff₀ (mul_pos hH hra)]
  unfold dem at h1; simp only at h1; nlinarith

lemma Nlo_mem (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) {t : Θ} (ht : t ∈ S) {H : ℝ}
    (hH : 0 < H) (a : Alg) (hne : (Bset E RI RS H a t).Nonempty) :
    Nlo E S RI RS H a t ∈ Bset E RI RS H a t := by
  rw [Nlo, if_pos ht]
  exact (Bset_closed hE hRI hRS ht hH a).csInf_mem hne (OrderBot.bddBelow _)

lemma Nlo_le (hE : Good E S M) {t : Θ} (ht : t ∈ S) {H : ℝ} (a : Alg) {N : ℝ≥0}
    (hN : N ∈ Bset E RI RS H a t) : Nlo E S RI RS H a t ≤ N := by
  rw [Nlo, if_pos ht]; exact csInf_le (OrderBot.bddBelow _) hN

lemma Nhi_mem (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) {t : Θ} (ht : t ∈ S) {H : ℝ}
    (hH : 0 < H) (a : Alg) (hne : (Bset E RI RS H a t).Nonempty) :
    Nhi E S RI RS H a t ∈ Bset E RI RS H a t := by
  rw [Nhi, if_pos ht]
  exact (Bset_closed hE hRI hRS ht hH a).csSup_mem hne (Bset_bdd hE hRI hRS ht hH a)

lemma le_Nhi (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) {t : Θ} (ht : t ∈ S) {H : ℝ}
    (hH : 0 < H) (a : Alg) {N : ℝ≥0} (hN : N ∈ Bset E RI RS H a t) : N ≤ Nhi E S RI RS H a t := by
  rw [Nhi, if_pos ht]; exact le_csSup (Bset_bdd hE hRI hRS ht hH a) hN

lemma has_iff (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) {t : Θ} (ht : t ∈ S) {H : ℝ}
    (hH : 0 < H) (a : Alg) :
    (Bset E RI RS H a t).Nonempty ↔ highInf E RI RS H a 0 t ≤ PhiQ E RI RS H t := by
  rw [← high_iff hE hRI hRS ht hH a 0]
  constructor
  · rintro ⟨N, hN⟩; exact ⟨N, bot_le, hN⟩
  · rintro ⟨N, -, hN⟩; exact ⟨N, hN⟩

lemma meas_Nlo (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) (hS : MeasurableSet S) {H : ℝ}
    (hH : 0 < H) (a : Alg) : Measurable (Nlo E S RI RS H a) := by
  apply measurable_of_Iic
  intro q
  have : Nlo E S RI RS H a ⁻¹' Iic q =
      (S ∩ ({t | lowInf E RI RS H a q t ≤ PhiQ E RI RS H t} ∪
        {t | highInf E RI RS H a 0 t ≤ PhiQ E RI RS H t}ᶜ)) ∪ Sᶜ := by
    ext t
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff]
    by_cases ht : t ∈ S
    · simp only [ht, true_and, not_true_eq_false, or_false]
      rw [← low_iff hE hRI hRS ht hH a q, ← has_iff hE hRI hRS ht hH a]
      constructor
      · intro hle
        by_cases hne : (Bset E RI RS H a t).Nonempty
        · exact Or.inl ⟨_, hle, Nlo_mem hE hRI hRS ht hH a hne⟩
        · exact Or.inr hne
      · rintro (⟨N, hNq, hN⟩ | hne)
        · exact (Nlo_le hE ht a hN).trans hNq
        · rw [Nlo, if_pos ht, not_nonempty_iff_eq_empty.1 hne, NNReal.sInf_empty]; exact bot_le
    · simp only [ht, false_and, not_false_eq_true, or_true, iff_true]
      rw [Nlo, if_neg ht]; exact bot_le
  rw [this]
  exact (hS.inter ((measurableSet_le (meas_lowInf hE H a q) (meas_PhiQ hE H)).union
    (measurableSet_le (meas_highInf hE H a 0) (meas_PhiQ hE H)).compl)).union hS.compl

lemma meas_Nhi (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) (hS : MeasurableSet S) {H : ℝ}
    (hH : 0 < H) (a : Alg) : Measurable (Nhi E S RI RS H a) := by
  apply measurable_of_Ici
  intro q
  have : Nhi E S RI RS H a ⁻¹' Ici q =
      (S ∩ ({t | highInf E RI RS H a q t ≤ PhiQ E RI RS H t} ∪ {_t | q ≤ 0})) ∪
        (Sᶜ ∩ {_t | q ≤ 0}) := by
    ext t
    simp only [mem_preimage, mem_Ici, mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff]
    by_cases ht : t ∈ S
    · simp only [ht, true_and, not_true_eq_false, false_and, or_false]
      rw [← high_iff hE hRI hRS ht hH a q]
      constructor
      · intro hle
        by_cases hne : (Bset E RI RS H a t).Nonempty
        · exact Or.inl ⟨_, hle, Nhi_mem hE hRI hRS ht hH a hne⟩
        · right
          rw [Nhi, if_pos ht, not_nonempty_iff_eq_empty.1 hne, csSup_empty] at hle; exact hle
      · rintro (⟨N, hNq, hN⟩ | hq)
        · exact hNq.trans (le_Nhi hE hRI hRS ht hH a hN)
        · exact hq.trans bot_le
    · simp only [ht, false_and, false_or, not_false_eq_true, true_and]
      rw [Nhi, if_neg ht]
  rw [this]
  have hq : MeasurableSet {_t : Θ | q ≤ 0} := MeasurableSet.const _
  exact (hS.inter ((measurableSet_le (meas_highInf hE H a q) (meas_PhiQ hE H)).union hq)).union
    (hS.compl.inter hq)

open Classical in
variable (E RI RS S) in
/-- The minimal-demand best response. -/
noncomputable def xlo (H : ℝ) (t : Θ) : Action :=
  if t ∈ S ∧ highInf E RI RS H .ICL 0 t ≤ PhiQ E RI RS H t ∧
      (¬ highInf E RI RS H .SFT 0 t ≤ PhiQ E RI RS H t ∨
        RI * (Nlo E S RI RS H .ICL t : ℝ) ≤ RS * (Nlo E S RI RS H .SFT t : ℝ))
  then (Alg.ICL, Nlo E S RI RS H .ICL t)
  else if t ∈ S then (Alg.SFT, Nlo E S RI RS H .SFT t) else (Alg.ICL, 0)

open Classical in
variable (E RI RS S) in
/-- The maximal-demand best response. -/
noncomputable def xhi (H : ℝ) (t : Θ) : Action :=
  if t ∈ S ∧ highInf E RI RS H .ICL 0 t ≤ PhiQ E RI RS H t ∧
      (¬ highInf E RI RS H .SFT 0 t ≤ PhiQ E RI RS H t ∨
        RS * (Nhi E S RI RS H .SFT t : ℝ) ≤ RI * (Nhi E S RI RS H .ICL t : ℝ))
  then (Alg.ICL, Nhi E S RI RS H .ICL t)
  else if t ∈ S then (Alg.SFT, Nhi E S RI RS H .SFT t) else (Alg.ICL, 0)

lemma meas_xlo (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) (hS : MeasurableSet S) {H : ℝ}
    (hH : 0 < H) : Measurable (xlo E S RI RS H) := by
  have m1 := meas_Nlo hE hRI hRS hS hH .ICL
  have m2 := meas_Nlo hE hRI hRS hS hH .SFT
  unfold xlo
  refine Measurable.ite ?_ (measurable_const.prodMk m1)
    (Measurable.ite hS (measurable_const.prodMk m2) measurable_const)
  refine hS.inter ((measurableSet_le (meas_highInf hE H _ 0) (meas_PhiQ hE H)).inter
    ((measurableSet_le (meas_highInf hE H _ 0) (meas_PhiQ hE H)).compl.union
      ?_))
  exact measurableSet_le (measurable_const.mul (m1.coe_nnreal_real))
    (measurable_const.mul (m2.coe_nnreal_real))

lemma meas_xhi (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) (hS : MeasurableSet S) {H : ℝ}
    (hH : 0 < H) : Measurable (xhi E S RI RS H) := by
  have m1 := meas_Nhi hE hRI hRS hS hH .ICL
  have m2 := meas_Nhi hE hRI hRS hS hH .SFT
  unfold xhi
  refine Measurable.ite ?_ (measurable_const.prodMk m1)
    (Measurable.ite hS (measurable_const.prodMk m2) measurable_const)
  refine hS.inter ((measurableSet_le (meas_highInf hE H _ 0) (meas_PhiQ hE H)).inter
    ((measurableSet_le (meas_highInf hE H _ 0) (meas_PhiQ hE H)).compl.union
      ?_))
  exact measurableSet_le (measurable_const.mul (m2.coe_nnreal_real))
    (measurable_const.mul (m1.coe_nnreal_real))

lemma xlo_spec (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) {t : Θ} (ht : t ∈ S) {H : ℝ}
    (hH : 0 < H) : xlo E S RI RS H t ∈ BRH E RI RS t H ∧
      ∀ y ∈ BRH E RI RS t H, dem RI RS (xlo E S RI RS H t) ≤ dem RI RS y := by
  have hI := has_iff hE hRI hRS ht hH .ICL (RI := RI) (RS := RS)
  have hS' := has_iff hE hRI hRS ht hH .SFT (RI := RI) (RS := RS)
  obtain ⟨z, hz⟩ := BRH_nonempty hE hRI hRS ht hH (RI := RI) (RS := RS)
  unfold xlo
  split_ifs with hc
  · obtain ⟨-, hcI, hc2⟩ := hc
    have hneI := hI.2 hcI
    refine ⟨Nlo_mem hE hRI hRS ht hH .ICL hneI, ?_⟩
    rintro ⟨b, N⟩ hy
    cases b with
    | ICL =>
      simp only [dem, rates]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (Nlo_le hE ht .ICL hy)) hRI.le
    | SFT =>
      rcases hc2 with hn | hle
      · exact absurd (hS'.1 ⟨N, hy⟩) hn
      · simp only [dem, rates]
        exact hle.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (Nlo_le hE ht .SFT hy)) hRS.le)
  · have hneS : (Bset E RI RS H .SFT t).Nonempty := by
      by_contra hn
      obtain ⟨b, N⟩ := z
      cases b with
      | SFT => exact hn ⟨N, hz⟩
      | ICL =>
        apply hc
        exact ⟨ht, hI.1 ⟨N, hz⟩, Or.inl fun h => hn (hS'.2 h)⟩
    refine ⟨Nlo_mem hE hRI hRS ht hH .SFT hneS, ?_⟩
    rintro ⟨b, N⟩ hy
    cases b with
    | SFT =>
      simp only [dem, rates]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (Nlo_le hE ht .SFT hy)) hRS.le
    | ICL =>
      have hcI := hI.1 ⟨N, hy⟩
      have : ¬ (¬ highInf E RI RS H .SFT 0 t ≤ PhiQ E RI RS H t ∨
          RI * (Nlo E S RI RS H .ICL t : ℝ) ≤ RS * (Nlo E S RI RS H .SFT t : ℝ)) :=
        fun h => hc ⟨ht, hcI, h⟩
      push_neg at this
      simp only [dem, rates]
      exact this.2.le.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (Nlo_le hE ht .ICL hy)) hRI.le)

lemma xhi_spec (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) {t : Θ} (ht : t ∈ S) {H : ℝ}
    (hH : 0 < H) : xhi E S RI RS H t ∈ BRH E RI RS t H ∧
      ∀ y ∈ BRH E RI RS t H, dem RI RS y ≤ dem RI RS (xhi E S RI RS H t) := by
  have hI := has_iff hE hRI hRS ht hH .ICL (RI := RI) (RS := RS)
  have hS' := has_iff hE hRI hRS ht hH .SFT (RI := RI) (RS := RS)
  obtain ⟨z, hz⟩ := BRH_nonempty hE hRI hRS ht hH (RI := RI) (RS := RS)
  unfold xhi
  split_ifs with hc
  · obtain ⟨-, hcI, hc2⟩ := hc
    have hneI := hI.2 hcI
    refine ⟨Nhi_mem hE hRI hRS ht hH .ICL hneI, ?_⟩
    rintro ⟨b, N⟩ hy
    cases b with
    | ICL =>
      simp only [dem, rates]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (le_Nhi hE hRI hRS ht hH .ICL hy)) hRI.le
    | SFT =>
      rcases hc2 with hn | hle
      · exact absurd (hS'.1 ⟨N, hy⟩) hn
      · simp only [dem, rates]
        exact (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (le_Nhi hE hRI hRS ht hH .SFT hy))
          hRS.le).trans hle
  · have hneS : (Bset E RI RS H .SFT t).Nonempty := by
      by_contra hn
      obtain ⟨b, N⟩ := z
      cases b with
      | SFT => exact hn ⟨N, hz⟩
      | ICL =>
        apply hc
        exact ⟨ht, hI.1 ⟨N, hz⟩, Or.inl fun h => hn (hS'.2 h)⟩
    refine ⟨Nhi_mem hE hRI hRS ht hH .SFT hneS, ?_⟩
    rintro ⟨b, N⟩ hy
    cases b with
    | SFT =>
      simp only [dem, rates]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (le_Nhi hE hRI hRS ht hH .SFT hy)) hRS.le
    | ICL =>
      have hcI := hI.1 ⟨N, hy⟩
      have : ¬ (¬ highInf E RI RS H .SFT 0 t ≤ PhiQ E RI RS H t ∨
          RS * (Nhi E S RI RS H .SFT t : ℝ) ≤ RI * (Nhi E S RI RS H .ICL t : ℝ)) :=
        fun h => hc ⟨ht, hcI, h⟩
      push_neg at this
      simp only [dem, rates]
      exact (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (le_Nhi hE hRI hRS ht hH .ICL hy))
        hRI.le).trans this.2.le

/-! ### No-crossing and one-sided limits -/

lemma cst_shift (t : Θ) (x : Action) (H H' : ℝ) :
    cst E RI RS t x H' = cst E RI RS t x H + ((dem RI RS x * (H' - H) : ℝ) : EReal) := by
  unfold cst; rw [add_assoc, ← EReal.coe_add]; congr 2; ring

lemma cst_mono (hRI : 0 < RI) (hRS : 0 < RS) (t : Θ) (x : Action) {H H' : ℝ} (h : H ≤ H') :
    cst E RI RS t x H ≤ cst E RI RS t x H' := by
  unfold cst; gcongr; exact dem_nonneg hRI hRS x

lemma nocross (hE : Good E S M) {t : Θ} (ht : t ∈ S) {H H' : ℝ} (hHH : H < H') {x y : Action}
    (hx : x ∈ BRH E RI RS t H) (hy : y ∈ BRH E RI RS t H') : dem RI RS y ≤ dem RI RS x := by
  have h1 := hx y
  have h2 := hy x
  obtain ⟨ex, hex⟩ := BRH_err_real hE ht hx
  obtain ⟨ey, hey⟩ := BRH_err_real hE ht hy
  simp only [cst, hex, hey, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
  nlinarith

variable (E RI RS S) in
noncomputable def dLo (H : ℝ) (t : Θ) : ℝ := dem RI RS (xlo E S RI RS H t)

variable (E RI RS S) in
noncomputable def dHi (H : ℝ) (t : Θ) : ℝ := dem RI RS (xhi E S RI RS H t)

lemma dLo_nonneg (hRI : 0 < RI) (hRS : 0 < RS) (H : ℝ) (t : Θ) : 0 ≤ dLo E S RI RS H t :=
  dem_nonneg hRI hRS _

lemma dHi_nonneg (hRI : 0 < RI) (hRS : 0 < RS) (H : ℝ) (t : Θ) : 0 ≤ dHi E S RI RS H t :=
  dem_nonneg hRI hRS _

lemma dHi_le_dLo (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) (t : Θ) {H H' : ℝ}
    (hH : 0 < H) (hHH : H < H') : dHi E S RI RS H' t ≤ dLo E S RI RS H t := by
  by_cases ht : t ∈ S
  · exact nocross hE ht hHH (xlo_spec hE hRI hRS ht hH).1
      (xhi_spec hE hRI hRS ht (hH.trans hHH)).1
  · simp [dHi, dLo, xhi, xlo, ht, dem]

lemma dLo_le_dHi (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) (t : Θ) {H : ℝ}
    (hH : 0 < H) : dLo E S RI RS H t ≤ dHi E S RI RS H t := by
  by_cases ht : t ∈ S
  · exact (xlo_spec hE hRI hRS ht hH).2 _ (xhi_spec hE hRI hRS ht hH).1
  · simp [dHi, dLo, xhi, xlo, ht, dem]

lemma dHi_le (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) (t : Θ) {H : ℝ}
    (hH : 0 < H) (hM : 0 ≤ M) : dHi E S RI RS H t ≤ M / H := by
  by_cases ht : t ∈ S
  · rw [le_div_iff₀ hH]; exact BRH_dem_le hE ht (xhi_spec hE hRI hRS ht hH).1
  · simp [dHi, xhi, ht, dem]; positivity

/-- Minimization over `{x | lo ≤ D(x) ≤ hi}`. -/
lemma attain_dem (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) {t : Θ} (ht : t ∈ S) (H : ℝ)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hlh : lo ≤ hi) :
    ∃ xK : Action, lo ≤ dem RI RS xK ∧ dem RI RS xK ≤ hi ∧
      ∀ x, lo ≤ dem RI RS x → dem RI RS x ≤ hi → cst E RI RS t xK H ≤ cst E RI RS t x H := by
  have key : ∀ a : Alg, ∃ N0 : ℝ≥0, lo ≤ dem RI RS (a, N0) ∧ dem RI RS (a, N0) ≤ hi ∧
      ∀ N : ℝ≥0, lo ≤ dem RI RS (a, N) → dem RI RS (a, N) ≤ hi →
        cst E RI RS t (a, N0) H ≤ cst E RI RS t (a, N) H := by
    intro a
    have hra := rates_pos hRI hRS a
    have hlo' : 0 ≤ lo / rates RI RS a := div_nonneg hlo hra.le
    obtain ⟨N0, hN0, hmin⟩ := attain_Icc hE ht a H (Real.toNNReal (lo / rates RI RS a))
      (Real.toNNReal (hi / rates RI RS a))
      (Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right hlh hra.le)) (RI := RI) (RS := RS)
    have conv : ∀ N : ℝ≥0, (lo ≤ dem RI RS (a, N) ∧ dem RI RS (a, N) ≤ hi) ↔
        N ∈ Icc (Real.toNNReal (lo / rates RI RS a)) (Real.toNNReal (hi / rates RI RS a)) := by
      intro N
      simp only [mem_Icc, dem, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hlo',
        Real.coe_toNNReal _ (div_nonneg (hlo.trans hlh) hra.le)]
      rw [div_le_iff₀ hra, le_div_iff₀ hra]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    obtain ⟨h1, h2⟩ := (conv N0).2 hN0
    exact ⟨N0, h1, h2, fun N hN1 hN2 => hmin N ((conv N).1 ⟨hN1, hN2⟩)⟩
  obtain ⟨NI, hI1, hI2, hI⟩ := key .ICL
  obtain ⟨NS, hS1, hS2, hS⟩ := key .SFT
  rcases le_total (cst E RI RS t (Alg.ICL, NI) H) (cst E RI RS t (Alg.SFT, NS) H) with h | h
  · refine ⟨_, hI1, hI2, ?_⟩
    rintro ⟨b, N⟩ h1 h2
    cases b with
    | ICL => exact hI N h1 h2
    | SFT => exact h.trans (hS N h1 h2)
  · refine ⟨_, hS1, hS2, ?_⟩
    rintro ⟨b, N⟩ h1 h2
    cases b with
    | ICL => exact h.trans (hI N h1 h2)
    | SFT => exact hS N h1 h2

/-- Right limit: demand cannot drop below the minimal best-response demand immediately to the
right of `H`. -/
lemma right_prop (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) (t : Θ) {H : ℝ} (hH : 0 < H)
    (c : ℝ) (hc : c < dLo E S RI RS H t) :
    ∃ δ > 0, ∀ H', H < H' → H' < H + δ → c < dHi E S RI RS H' t := by
  by_cases ht : t ∈ S
  swap
  · refine ⟨1, one_pos, fun H' _ _ => ?_⟩
    have : dLo E S RI RS H t = 0 := by simp [dLo, xlo, ht, dem]
    have : dHi E S RI RS H' t = 0 := by simp [dHi, xhi, ht, dem]
    linarith
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact ⟨1, one_pos, fun H' _ _ => lt_of_lt_of_le hc0 (dHi_nonneg hRI hRS H' t)⟩
  obtain ⟨hxs, hxmin⟩ := xlo_spec hE hRI hRS ht hH (RI := RI) (RS := RS)
  set xs := xlo E S RI RS H t
  obtain ⟨es, hes, -⟩ := BRH_cst_real hE ht hxs
  obtain ⟨xK, -, hK2, hKmin⟩ := attain_dem hE hRI hRS ht H 0 c le_rfl hc0 (RI := RI) (RS := RS)
  -- `xK` is not a best response, so its cost is strictly larger
  have hgap : (es : EReal) < cst E RI RS t xK H := by
    rw [← hes]
    by_contra hle; push_neg at hle
    have : xK ∈ BRH E RI RS t H := fun y => hle.trans (hxs y)
    have := hxmin xK this
    unfold dLo at hc; linarith
  set D := dem RI RS xs
  have hD := dem_nonneg hRI hRS xs (RI := RI) (RS := RS)
  -- choose `δ`
  obtain ⟨δ, hδ, hδgap⟩ : ∃ δ > 0, ((es + D * δ : ℝ) : EReal) < cst E RI RS t xK H := by
    by_cases htop : cst E RI RS t xK H = ⊤
    · exact ⟨1, one_pos, by rw [htop]; exact EReal.coe_lt_top _⟩
    · have hnb : cst E RI RS t xK H ≠ ⊥ := ne_bot_of_gt hgap
      set g := (cst E RI RS t xK H).toReal
      have hg : (g : EReal) = cst E RI RS t xK H := EReal.coe_toReal htop hnb
      rw [← hg, EReal.coe_lt_coe_iff] at hgap
      refine ⟨(g - es) / (D + 1), div_pos (by linarith) (by linarith), ?_⟩
      rw [← hg, EReal.coe_lt_coe_iff]
      have : D * ((g - es) / (D + 1)) < g - es := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      linarith
  refine ⟨δ, hδ, fun H' hH1 hH2 => ?_⟩
  by_contra hle; push_neg at hle
  have hH'pos : 0 < H' := hH.trans hH1
  obtain ⟨hxh, hxhmax⟩ := xhi_spec hE hRI hRS ht hH'pos (RI := RI) (RS := RS)
  set x' := xhi E S RI RS H' t
  have hx'K : dem RI RS x' ≤ c := hle
  have c1 : cst E RI RS t xK H ≤ cst E RI RS t x' H' :=
    (hKmin x' (dem_nonneg hRI hRS x') hx'K).trans (cst_mono hRI hRS t x' hH1.le)
  have c2 : cst E RI RS t x' H' ≤ cst E RI RS t xs H' := hxh xs
  have c3 : cst E RI RS t xs H' = ((es + D * (H' - H) : ℝ) : EReal) := by
    rw [cst_shift t xs H H', hes, ← EReal.coe_add]
  have c4 : ((es + D * (H' - H) : ℝ) : EReal) ≤ ((es + D * δ : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]; nlinarith
  exact absurd (c1.trans (c2.trans (c3.le.trans c4))) (not_le.2 hδgap)

/-- Left limit: demand cannot exceed the maximal best-response demand immediately to the left of
`H`. -/
lemma left_prop (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) (t : Θ) {H : ℝ} (hH : 0 < H)
    (c : ℝ) (hc : dHi E S RI RS H t < c) :
    ∃ δ > 0, ∀ H', H - δ < H' → H' < H → dLo E S RI RS H' t < c := by
  by_cases ht : t ∈ S
  swap
  · refine ⟨1, one_pos, fun H' _ _ => ?_⟩
    have : dHi E S RI RS H t = 0 := by simp [dHi, xhi, ht, dem]
    have : dLo E S RI RS H' t = 0 := by simp [dLo, xlo, ht, dem]
    linarith
  have hM := M_nonneg hE ht
  set B := 2 * M / H + 1 with hB
  have hc0 : 0 < c := lt_of_le_of_lt (dHi_nonneg hRI hRS H t) hc
  -- any best response at `H' > H/2` has demand `< B`
  have hsmall : ∀ H', H / 2 < H' → ∀ x ∈ BRH E RI RS t H', dem RI RS x < B := by
    intro H' hH' x hx
    have h1 := BRH_dem_le hE ht hx
    have hH'pos : 0 < H' := lt_trans (by linarith) hH'
    have : dem RI RS x ≤ M / H' := by rw [le_div_iff₀ hH'pos]; exact h1
    have : M / H' ≤ 2 * M / H := by
      rw [div_le_div_iff₀ hH'pos hH]; nlinarith
    linarith
  rcases lt_or_ge B c with hBc | hBc
  · refine ⟨H / 2, by linarith, fun H' hH1 _ => ?_⟩
    have hH' : H / 2 < H' := by linarith
    have := hsmall H' hH' _ (xlo_spec hE hRI hRS ht (by linarith)).1
    unfold dLo; linarith
  obtain ⟨hxs, -⟩ := xlo_spec hE hRI hRS ht hH (RI := RI) (RS := RS)
  obtain ⟨hxh, hxhmax⟩ := xhi_spec hE hRI hRS ht hH (RI := RI) (RS := RS)
  set xs := xlo E S RI RS H t
  obtain ⟨es, hes, -⟩ := BRH_cst_real hE ht hxs
  obtain ⟨xK, hK1, -, hKmin⟩ := attain_dem hE hRI hRS ht H c B hc0.le hBc (RI := RI) (RS := RS)
  have hgap : (es : EReal) < cst E RI RS t xK H := by
    rw [← hes]
    by_contra hle; push_neg at hle
    have : xK ∈ BRH E RI RS t H := fun y => hle.trans (hxs y)
    have := hxhmax xK this
    unfold dHi at hc; linarith
  have hBpos : 0 < B := by rw [hB]; positivity
  obtain ⟨δ, hδ, hδH, hδgap⟩ : ∃ δ > 0, δ ≤ H / 2 ∧ ((es + B * δ : ℝ) : EReal) < cst E RI RS t xK H := by
    by_cases htop : cst E RI RS t xK H = ⊤
    · exact ⟨H / 2, by linarith, le_rfl, by rw [htop]; exact EReal.coe_lt_top _⟩
    · have hnb : cst E RI RS t xK H ≠ ⊥ := ne_bot_of_gt hgap
      set g := (cst E RI RS t xK H).toReal
      have hg : (g : EReal) = cst E RI RS t xK H := EReal.coe_toReal htop hnb
      rw [← hg, EReal.coe_lt_coe_iff] at hgap
      refine ⟨min (H / 2) ((g - es) / (B + 1)), lt_min (by linarith) (div_pos (by linarith)
        (by linarith)), min_le_left _ _, ?_⟩
      rw [← hg, EReal.coe_lt_coe_iff]
      have h1 : B * min (H / 2) ((g - es) / (B + 1)) ≤ B * ((g - es) / (B + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hBpos.le
      have h2 : B * ((g - es) / (B + 1)) < g - es := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      linarith
  refine ⟨δ, hδ, fun H' hH1 hH2 => ?_⟩
  by_contra hle; push_neg at hle
  have hH'h : H / 2 < H' := by linarith
  have hH'pos : 0 < H' := lt_trans (by linarith) hH'h
  obtain ⟨hxl, -⟩ := xlo_spec hE hRI hRS ht hH'pos (RI := RI) (RS := RS)
  set x' := xlo E S RI RS H' t
  have hx'c : c ≤ dem RI RS x' := hle
  have hx'B : dem RI RS x' < B := hsmall H' hH'h x' hxl
  obtain ⟨e', he', -⟩ := BRH_cst_real hE ht hxl
  have c1 : cst E RI RS t xK H ≤ cst E RI RS t x' H := hKmin x' hx'c hx'B.le
  have c2 : cst E RI RS t x' H = ((e' + dem RI RS x' * (H - H') : ℝ) : EReal) := by
    rw [cst_shift t x' H' H, he', ← EReal.coe_add]
  have c3 : cst E RI RS t x' H' ≤ cst E RI RS t xs H' := hxl xs
  have c4 : cst E RI RS t xs H' ≤ cst E RI RS t xs H := cst_mono hRI hRS t xs hH2.le
  rw [he', hes] at *
  have c5 : e' ≤ es := by
    have := c3.trans c4; rw [he', hes, EReal.coe_le_coe_iff] at this; exact this
  have c6 : e' + dem RI RS x' * (H - H') ≤ es + B * δ := by
    have : dem RI RS x' * (H - H') ≤ B * δ := by
      apply mul_le_mul hx'B.le (by linarith) (by linarith) hBpos.le
    linarith
  have := c1.trans (c2.le.trans (EReal.coe_le_coe_iff.2 c6))
  exact absurd this (not_le.2 hδgap)

end Exist

end SFTvsICL

namespace SFTvsICL

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Exist

variable {Θ : Type*} [MeasurableSpace Θ]
variable {E : Θ → Alg → ℝ≥0 → EReal} {S : Set Θ} {M RI RS : ℝ}

lemma meas_dem : Measurable (dem RI RS) :=
  ((Measurable.of_discrete (f := rates RI RS)).comp measurable_fst).mul
    measurable_snd.coe_nnreal_real

lemma meas_dHi (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) (hS : MeasurableSet S) {H : ℝ}
    (hH : 0 < H) : Measurable (dHi E S RI RS H) := meas_dem.comp (meas_xhi hE hRI hRS hS hH)

lemma meas_dLo (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) (hS : MeasurableSet S) {H : ℝ}
    (hH : 0 < H) : Measurable (dLo E S RI RS H) := meas_dem.comp (meas_xlo hE hRI hRS hS hH)

variable (E RI RS S) in
noncomputable def Uf (T : Measure Θ) (H : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (dHi E S RI RS H t) ∂T

variable (E RI RS S) in
noncomputable def Lf (T : Measure Θ) (H : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (dLo E S RI RS H t) ∂T

lemma Uf_le_Lf (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) (T : Measure Θ) {H H' : ℝ}
    (hH : 0 < H) (hHH : H < H') : Uf E S RI RS T H' ≤ Lf E S RI RS T H :=
  lintegral_mono fun t => ENNReal.ofReal_le_ofReal (dHi_le_dLo hE hRI hRS t hH hHH)

lemma Lf_le_Uf (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) (T : Measure Θ) {H : ℝ}
    (hH : 0 < H) : Lf E S RI RS T H ≤ Uf E S RI RS T H :=
  lintegral_mono fun t => ENNReal.ofReal_le_ofReal (dLo_le_dHi hE hRI hRS t hH)

lemma Uf_le_bound (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) (T : Measure Θ)
    [IsProbabilityMeasure T] {H : ℝ} (hH : 0 < H) (hM : 0 ≤ M) :
    Uf E S RI RS T H ≤ ENNReal.ofReal (M / H) := by
  calc Uf E S RI RS T H ≤ ∫⁻ _, ENNReal.ofReal (M / H) ∂T :=
        lintegral_mono fun t => ENNReal.ofReal_le_ofReal (dHi_le hE hRI hRS t hH hM)
    _ = _ := by simp

lemma Uf_ne_top (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) (T : Measure Θ)
    [IsProbabilityMeasure T] {H : ℝ} (hH : 0 < H) (hM : 0 ≤ M) : Uf E S RI RS T H ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Uf_le_bound hE hRI hRS T hH hM)

theorem fixed_point (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) (hS : MeasurableSet S)
    (hM : 0 ≤ M) (T : Measure Θ) [IsProbabilityMeasure T] (F : ℝ≥0 → ℝ) (hFpos : ∀ R, 0 < F R)
    (hFm : StrictMono F) (hFc : Continuous F) :
    ∃ R : ℝ≥0, Lf E S RI RS T (F R) ≤ R ∧ (R : ℝ≥0∞) ≤ Uf E S RI RS T (F R) := by
  set A := {R : ℝ≥0 | (R : ℝ≥0∞) ≤ Uf E S RI RS T (F R)} with hAdef
  have hbdd : BddAbove A := by
    refine ⟨(M / F 0).toNNReal, fun R hR => ?_⟩
    have h1 := hR.trans ((Uf_le_bound hE hRI hRS T (hFpos R) hM).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hM (hFpos 0)
        (hFm.monotone (bot_le : ⊥ ≤ R)))))
    exact ENNReal.coe_le_coe.1 h1
  have h0 : (0 : ℝ≥0) ∈ A := by simp [A]
  set R0 := sSup A with hR0
  refine ⟨R0, ?_, ?_⟩
  · -- `L(R0) ≤ R0`
    obtain ⟨u, hu_anti, hu_gt, hu_lim⟩ := exists_seq_strictAnti_tendsto R0
    have hnot : ∀ n, Uf E S RI RS T (F (u n)) < u n := fun n => by
      have : u n ∉ A := fun hA => absurd (le_csSup hbdd hA) (not_le.2 (hu_gt n))
      simpa [A] using this
    set f : ℕ → Θ → ℝ≥0∞ := fun n t => ENNReal.ofReal (dHi E S RI RS (F (u n)) t) with hf
    have hmono : Monotone f := by
      intro n m hnm t
      rcases eq_or_lt_of_le hnm with h | h
      · rw [h]
      · exact ENNReal.ofReal_le_ofReal ((dHi_le_dLo hE hRI hRS t (hFpos _) (hFm (hu_anti h))).trans
          (dLo_le_dHi hE hRI hRS t (hFpos _)))
    have hint : ∫⁻ t, ⨆ n, f n t ∂T = ⨆ n, ∫⁻ t, f n t ∂T :=
      lintegral_iSup (fun n => (meas_dHi hE hRI hRS hS (hFpos (u n))).ennreal_ofReal) hmono
    have hFt : Tendsto (fun n => F (u n)) atTop (𝓝 (F R0)) := (hFc.tendsto R0).comp hu_lim
    have hpt : ∀ t, ENNReal.ofReal (dLo E S RI RS (F R0) t) ≤ ⨆ n, f n t := by
      intro t
      refine le_of_forall_lt fun c hc => ?_
      have hct : c ≠ ⊤ := ne_top_of_lt hc
      have hlt : c.toReal < dLo E S RI RS (F R0) t := (ENNReal.lt_ofReal_iff_toReal_lt hct).1 hc
      obtain ⟨δ, hδ, hδ'⟩ := right_prop hE hRI hRS t (hFpos R0) _ hlt
      obtain ⟨n, hn⟩ := (hFt.eventually (Iio_mem_nhds (by linarith : F R0 < F R0 + δ))).exists
      have h2 := hδ' _ (hFm (hu_gt n)) hn
      refine lt_of_lt_of_le ?_ (le_iSup _ n)
      rw [← ENNReal.ofReal_toReal hct]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg h2)).2 h2
    calc Lf E S RI RS T (F R0) ≤ ∫⁻ t, ⨆ n, f n t ∂T := lintegral_mono hpt
      _ = ⨆ n, ∫⁻ t, f n t ∂T := hint
      _ ≤ R0 := iSup_le fun n => by
          have hlim : Tendsto (fun m => ((u m : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 (R0 : ℝ≥0∞)) :=
            ENNReal.tendsto_coe.2 hu_lim
          refine ge_of_tendsto hlim ?_
          filter_upwards [eventually_ge_atTop n] with m hm
          exact (lintegral_mono fun t => hmono hm t).trans (hnot m).le
  · -- `R0 ≤ U(R0)`
    rcases eq_or_lt_of_le (bot_le : (⊥ : ℝ≥0) ≤ R0) with h | hpos
    · rw [← h]; simp
    have key : ∀ R < R0, (R0 : ℝ≥0∞) ≤ Lf E S RI RS T (F R) := by
      intro R hR
      refine le_of_forall_lt fun c hc => ?_
      have hc' : c ≠ ⊤ := ne_top_of_lt hc
      have hcR : c.toNNReal < R0 := by
        rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hc']; exact hc
      obtain ⟨R'', hR''A, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (max_lt hcR hR)
      have h1 : c.toNNReal < R'' := lt_of_le_of_lt (le_max_left _ _) hlt
      have h2 : R < R'' := lt_of_le_of_lt (le_max_right _ _) hlt
      calc c = (c.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hc').symm
        _ < R'' := ENNReal.coe_lt_coe.2 h1
        _ ≤ Uf E S RI RS T (F R'') := hR''A
        _ ≤ Lf E S RI RS T (F R) := Uf_le_Lf hE hRI hRS T (hFpos R) (hFm h2)
    obtain ⟨u, hu_mono, hu_mem, hu_lim⟩ := exists_seq_strictMono_tendsto' hpos
    set f : ℕ → Θ → ℝ≥0∞ := fun n t => ENNReal.ofReal (dLo E S RI RS (F (u n)) t) with hf
    have hanti : Antitone f := by
      intro n m hnm t
      rcases eq_or_lt_of_le hnm with h | h
      · rw [h]
      · exact ENNReal.ofReal_le_ofReal ((dLo_le_dHi hE hRI hRS t (hFpos _)).trans
          (dHi_le_dLo hE hRI hRS t (hFpos _) (hFm (hu_mono h))))
    have hfin : ∫⁻ t, f 0 t ∂T ≠ ⊤ :=
      ne_top_of_le_ne_top (Uf_ne_top hE hRI hRS T (hFpos (u 0)) hM)
        (Lf_le_Uf hE hRI hRS T (hFpos (u 0)))
    have hint : ∫⁻ t, ⨅ n, f n t ∂T = ⨅ n, ∫⁻ t, f n t ∂T :=
      lintegral_iInf (fun n => (meas_dLo hE hRI hRS hS (hFpos (u n))).ennreal_ofReal) hanti hfin
    have hFt : Tendsto (fun n => F (u n)) atTop (𝓝 (F R0)) := (hFc.tendsto R0).comp hu_lim
    have hpt : ∀ t, ⨅ n, f n t ≤ ENNReal.ofReal (dHi E S RI RS (F R0) t) := by
      intro t
      refine le_of_forall_gt fun c hc => ?_
      by_cases hct : c = ⊤
      · rw [hct]; exact lt_of_le_of_lt (iInf_le _ 0) ENNReal.ofReal_lt_top
      have hlt : dHi E S RI RS (F R0) t < c.toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal (dHi_nonneg hRI hRS _ t) hct).1 hc
      obtain ⟨δ, hδ, hδ'⟩ := left_prop hE hRI hRS t (hFpos R0) _ hlt
      obtain ⟨n, hn⟩ := (hFt.eventually (Ioi_mem_nhds (by linarith : F R0 - δ < F R0))).exists
      have h2 := hδ' (F (u n)) hn (hFm (hu_mem n).2)
      refine lt_of_le_of_lt (iInf_le _ n) ?_
      exact (ENNReal.ofReal_lt_iff_lt_toReal (dLo_nonneg hRI hRS _ t) hct).2 h2
    calc (R0 : ℝ≥0∞) ≤ ⨅ n, ∫⁻ t, f n t ∂T := le_iInf fun n => key _ (hu_mem n).2
      _ = ∫⁻ t, ⨅ n, f n t ∂T := hint.symm
      _ ≤ Uf E S RI RS T (F R0) := lintegral_mono hpt

theorem exists_eq (hE : Good E S M) (hRI : 0 < RI) (hRS : 0 < RS) (hS : MeasurableSet S)
    (hM : 0 ≤ M) (T : Measure Θ) [IsProbabilityMeasure T] (hTS : T Sᶜ = 0) (p : ℝ) (hp : 0 < p)
    (h : ℝ≥0 → ℝ) (hh0 : ∀ x, 0 ≤ h x) (hhm : StrictMono h) (hhc : Continuous h) :
    ∃ (π : Kernel Θ Action) (R : ℝ≥0),
      (⟨E, rates RI RS, p, h, T, univ⟩ : LSCG Θ).IsEquilibrium π R := by
  set F : ℝ≥0 → ℝ := fun R => p + h R with hF
  have hFpos : ∀ R, 0 < F R := fun R => by simp only [hF]; linarith [hh0 R]
  have hFm : StrictMono F := fun a b hab => by simp only [hF]; linarith [hhm hab]
  have hFc : Continuous F := continuous_const.add hhc
  obtain ⟨R0, hb, ha⟩ := fixed_point hE hRI hRS hS hM T F hFpos hFm hFc
  set H := F R0 with hHdef
  have hH : 0 < H := hFpos R0
  set u := Uf E S RI RS T H with hu
  set l := Lf E S RI RS T H with hl
  have hu_ne : u ≠ ⊤ := Uf_ne_top hE hRI hRS T hH hM
  have hl_ne : l ≠ ⊤ := ne_top_of_le_ne_top hu_ne (Lf_le_Uf hE hRI hRS T hH)
  set uR := u.toReal
  set lR := l.toReal
  set r : ℝ := (R0 : ℝ)
  have hru : r ≤ uR := by
    have := ENNReal.toReal_mono hu_ne ha; simpa using this
  have hlr : lR ≤ r := by
    have := ENNReal.toReal_mono ENNReal.coe_ne_top hb; simpa using this
  set lam : ℝ := if lR < uR then (r - lR) / (uR - lR) else 1 with hlam
  have hlam0 : 0 ≤ lam := by
    simp only [hlam]; split_ifs with hc
    · exact div_nonneg (by linarith) (by linarith)
    · norm_num
  have hlam1 : lam ≤ 1 := by
    simp only [hlam]; split_ifs with hc
    · rw [div_le_one (by linarith)]; linarith
    · norm_num
  have hmix : lam * uR + (1 - lam) * lR = r := by
    simp only [hlam]; split_ifs with hc
    · have hne : uR - lR ≠ 0 := by linarith
      field_simp; ring
    · have : uR = lR := le_antisymm (not_lt.1 hc) (hlr.trans hru)
      have : r = uR := le_antisymm hru (this ▸ hlr)
      linarith
  have hxhi := meas_xhi hE hRI hRS hS hH (RI := RI) (RS := RS)
  have hxlo := meas_xlo hE hRI hRS hS hH (RI := RI) (RS := RS)
  let κf : Θ → Measure Action := fun t =>
    ENNReal.ofReal lam • Measure.dirac (xhi E S RI RS H t) +
      ENNReal.ofReal (1 - lam) • Measure.dirac (xlo E S RI RS H t)
  have hκm : Measurable κf := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    simp only [κf, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    exact (measurable_const.mul ((measurable_one.indicator hs).comp hxhi)).add
      (measurable_const.mul ((measurable_one.indicator hs).comp hxlo))
  let κ : Kernel Θ Action := ⟨κf, hκm⟩
  have hκ : ∀ t, κ t = κf t := fun t => rfl
  refine ⟨κ, R0, ?_, ?_, ?_⟩
  · refine ⟨fun t => ⟨?_⟩⟩
    rw [hκ]
    simp only [κf, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hlam0 (by linarith)]
    simp
  · filter_upwards [(mem_ae_iff.2 hTS : ∀ᵐ t ∂T, t ∈ S)] with t ht
    rw [hκ]
    simp only [κf]
    rw [ae_add_measure_iff]
    constructor
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_eq]
      exact ⟨mem_univ _, fun y _ => (xhi_spec hE hRI hRS ht hH).1 y⟩
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_eq]
      exact ⟨mem_univ _, fun y _ => (xlo_spec hE hRI hRS ht hH).1 y⟩
  · simp only [LSCG.congestion]
    have hin : ∀ t, ∫⁻ x, ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)) ∂(κ t) =
        ENNReal.ofReal lam * ENNReal.ofReal (dHi E S RI RS H t) +
          ENNReal.ofReal (1 - lam) * ENNReal.ofReal (dLo E S RI RS H t) := by
      intro t
      rw [hκ]
      simp only [κf]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac, lintegral_dirac]
      rfl
    simp_rw [hin]
    rw [lintegral_add_left ((meas_dHi hE hRI hRS hS hH).ennreal_ofReal.const_mul _),
      lintegral_const_mul _ (meas_dHi hE hRI hRS hS hH).ennreal_ofReal,
      lintegral_const_mul _ (meas_dLo hE hRI hRS hS hH).ennreal_ofReal]
    change ENNReal.ofReal lam * u + ENNReal.ofReal (1 - lam) * l = R0
    rw [← ENNReal.ofReal_toReal hu_ne, ← ENNReal.ofReal_toReal hl_ne,
      ← ENNReal.ofReal_mul hlam0, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (mul_nonneg hlam0 ENNReal.toReal_nonneg)
        (mul_nonneg (by linarith) ENNReal.toReal_nonneg)]
    change ENNReal.ofReal (lam * uR + (1 - lam) * lR) = R0
    rw [hmix]
    simp [r]

end Exist

end SFTvsICL

namespace SFTvsICL

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

lemma zeta_pos (t : UserType) (ht : IsFeasibleType t) : 0 < t.zeta := by
  obtain ⟨_, _, _, _, _, hm, hp, hτ⟩ := ht
  unfold UserType.zeta
  have : 0 ≤ 2 * t.sigbar ^ 2 / t.piv := by positivity
  nlinarith [sq_nonneg t.m, mul_pos hm hm]

/-- The errors (4.1) of a feasible type are non-negative. -/
lemma err41_nonneg (α : ℝ) (t : UserType) (ht : IsFeasibleType t) (a : Alg) (N : ℝ≥0) :
    0 ≤ err41 α t a N := by
  have hz := zeta_pos t ht
  obtain ⟨hd, hr0, hrd, hsb, hst, hm, hp, hτ⟩ := ht
  have hdr : 0 ≤ t.d - t.r := by linarith
  have hs : 0 ≤ (N : ℝ) ^ α := Real.rpow_nonneg N.2 α
  cases a with
  | ICL =>
    simp only [err41]
    exact_mod_cast (by positivity : (0:ℝ) ≤ t.r * t.sigt ^ 2 * (2 * t.sigbar ^ 4 * (N : ℝ) ^ α +
      t.sigt ^ 2 * t.piv ^ 2 * t.zeta) / (t.sigbar ^ 2 * (N : ℝ) ^ α + t.sigt ^ 2 * t.piv) ^ 2 +
      (t.d - t.r) * t.tau)
  | SFT =>
    simp only [err41]
    split_ifs
    · exact le_top
    · exact_mod_cast (by positivity : (0:ℝ) ≤ 2 * t.r * t.sigt ^ 2 * t.zeta /
        ((N : ℝ) ^ α * t.zeta + 2 * t.sigt ^ 2) + 2 * (t.d - t.r) * t.sigt ^ 2 / (N : ℝ) ^ α)

/-- The ICL error at `Ñ = 0`. -/
noncomputable def E0 (t : UserType) : ℝ :=
  t.r * t.sigt ^ 2 * (2 * t.sigbar ^ 4 * 0 + t.sigt ^ 2 * t.piv ^ 2 * t.zeta) /
    (t.sigbar ^ 2 * 0 + t.sigt ^ 2 * t.piv) ^ 2 + (t.d - t.r) * t.tau

lemma err41_ICL_zero (α : ℝ) (hα : 0 < α) (t : UserType) :
    err41 α t .ICL 0 = ((E0 t : ℝ) : EReal) := by
  simp only [err41, E0, NNReal.coe_zero, Real.zero_rpow hα.ne']

@[fun_prop] lemma continuous_d : Continuous UserType.d := by unfold UserType.d; fun_prop
@[fun_prop] lemma continuous_r : Continuous UserType.r := by unfold UserType.r; fun_prop
@[fun_prop] lemma continuous_sigbar : Continuous UserType.sigbar := by
  unfold UserType.sigbar; fun_prop
@[fun_prop] lemma continuous_sigt : Continuous UserType.sigt := by unfold UserType.sigt; fun_prop
@[fun_prop] lemma continuous_m : Continuous UserType.m := by unfold UserType.m; fun_prop
@[fun_prop] lemma continuous_piv : Continuous UserType.piv := by unfold UserType.piv; fun_prop
@[fun_prop] lemma continuous_tau : Continuous UserType.tau := by unfold UserType.tau; fun_prop

lemma E0_continuousOn (S : Set UserType) (hS : ∀ t ∈ S, IsFeasibleType t) :
    ContinuousOn E0 S := by
  have hpi : ∀ t ∈ S, t.piv ≠ 0 := fun t ht => (hS t ht).2.2.2.2.2.2.1.ne'
  have hz : ContinuousOn UserType.zeta S := by
    unfold UserType.zeta
    apply ContinuousOn.add _ (by fun_prop)
    apply ContinuousOn.add (by fun_prop)
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht; exact hpi t ht
  unfold E0
  apply ContinuousOn.add
  · apply ContinuousOn.div
    · apply ContinuousOn.mul (by fun_prop)
      apply ContinuousOn.add (by fun_prop)
      apply ContinuousOn.mul (by fun_prop) hz
    · fun_prop
    · intro t ht
      have := hS t ht
      have : 0 < t.sigt := this.2.2.2.2.1
      have : 0 < t.piv := (hS t ht).2.2.2.2.2.2.1
      positivity
  · fun_prop

@[fun_prop] lemma measurable_d : Measurable UserType.d := continuous_d.measurable
@[fun_prop] lemma measurable_r : Measurable UserType.r := continuous_r.measurable
@[fun_prop] lemma measurable_sigbar : Measurable UserType.sigbar := continuous_sigbar.measurable
@[fun_prop] lemma measurable_sigt : Measurable UserType.sigt := continuous_sigt.measurable
@[fun_prop] lemma measurable_m : Measurable UserType.m := continuous_m.measurable
@[fun_prop] lemma measurable_piv : Measurable UserType.piv := continuous_piv.measurable
@[fun_prop] lemma measurable_tau : Measurable UserType.tau := continuous_tau.measurable
@[fun_prop] lemma measurable_zeta : Measurable UserType.zeta := by
  unfold UserType.zeta; fun_prop

open Filter Topology Set

/-- The real ICL error formula. -/
noncomputable def gI (α : ℝ) (t : UserType) (N : ℝ≥0) : ℝ :=
  t.r * t.sigt ^ 2 * (2 * t.sigbar ^ 4 * (N : ℝ) ^ α + t.sigt ^ 2 * t.piv ^ 2 * t.zeta) /
    (t.sigbar ^ 2 * (N : ℝ) ^ α + t.sigt ^ 2 * t.piv) ^ 2 + (t.d - t.r) * t.tau

/-- The real SFT error formula. -/
noncomputable def gS (α : ℝ) (t : UserType) (N : ℝ≥0) : ℝ :=
  2 * t.r * t.sigt ^ 2 * t.zeta / ((N : ℝ) ^ α * t.zeta + 2 * t.sigt ^ 2) +
    2 * (t.d - t.r) * t.sigt ^ 2 / (N : ℝ) ^ α

lemma err41_ICL_eq' (α : ℝ) (t : UserType) (N : ℝ≥0) :
    err41 α t .ICL N = ((gI α t N : ℝ) : EReal) := rfl

lemma err41_SFT_eq' (α : ℝ) (t : UserType) (N : ℝ≥0) :
    err41 α t .SFT N = if N = 0 ∧ t.r < t.d then ⊤ else ((gS α t N : ℝ) : EReal) := rfl

lemma cont_rpow {α : ℝ} (hα : 0 < α) : Continuous (fun N : ℝ≥0 => (N : ℝ) ^ α) :=
  (Real.continuous_rpow_const hα.le).comp NNReal.continuous_coe

lemma err41_ICL_cont {α : ℝ} (hα : 0 < α) (t : UserType) (ht : IsFeasibleType t) :
    Continuous (err41 α t .ICL) := by
  have hden : ∀ N : ℝ≥0, (t.sigbar ^ 2 * (N : ℝ) ^ α + t.sigt ^ 2 * t.piv) ^ 2 ≠ 0 := by
    intro N
    have := Real.rpow_nonneg N.2 α
    obtain ⟨_, _, _, _, hst, _, hp, _⟩ := ht
    positivity
  have hc := cont_rpow hα
  have : err41 α t .ICL = fun N => ((gI α t N : ℝ) : EReal) := rfl
  rw [this]
  refine continuous_coe_real_ereal.comp ?_
  unfold gI
  exact Continuous.add (Continuous.div (by fun_prop) (by fun_prop) hden) continuous_const

lemma err41_SFT_cont {α : ℝ} (hα : 0 < α) (t : UserType) (ht : IsFeasibleType t) :
    Continuous (err41 α t .SFT) := by
  have hz := zeta_pos t ht
  obtain ⟨hd, hr0, hrd, hsb, hst, hm, hp, hτ⟩ := ht
  have hc := cont_rpow hα
  have hden1 : ∀ N : ℝ≥0, (N : ℝ) ^ α * t.zeta + 2 * t.sigt ^ 2 ≠ 0 := by
    intro N; have := Real.rpow_nonneg N.2 α; positivity
  rcases eq_or_lt_of_le hrd with heq | hlt
  · -- `r = d`
    have : err41 α t .SFT = fun N : ℝ≥0 =>
        ((2 * t.r * t.sigt ^ 2 * t.zeta / ((N : ℝ) ^ α * t.zeta + 2 * t.sigt ^ 2) : ℝ) : EReal) := by
      funext N
      rw [err41_SFT_eq']
      simp [heq, gS]
    rw [this]
    exact continuous_coe_real_ereal.comp (Continuous.div (by fun_prop) (by fun_prop) hden1)
  · rw [continuous_iff_continuousAt]
    intro N0
    by_cases hN0 : N0 = 0
    · subst hN0
      have hv : err41 α t .SFT 0 = ⊤ := by rw [err41_SFT_eq']; simp [hlt]
      show Tendsto _ _ _
      rw [hv, EReal.tendsto_nhds_top_iff_real]
      intro K
      set c := 2 * (t.d - t.r) * t.sigt ^ 2 with hcdef
      have hcpos : 0 < c := by
        have : 0 < t.d - t.r := by linarith
        positivity
      set ε := c / (|K| + 1) with hε
      have hεpos : 0 < ε := by positivity
      have hlim : Tendsto (fun N : ℝ≥0 => (N : ℝ) ^ α) (𝓝 0) (𝓝 0) := by
        have := hc.tendsto 0
        simpa [Real.zero_rpow hα.ne'] using this
      filter_upwards [hlim.eventually (Iio_mem_nhds hεpos)] with N hN
      by_cases hN' : N = 0
      · rw [err41_SFT_eq']; simp [hN', hlt]
      · rw [err41_SFT_eq', if_neg (fun h => hN' h.1)]
        have hNpos : 0 < (N : ℝ) ^ α :=
          Real.rpow_pos_of_pos (lt_of_le_of_ne N.2 (fun h => hN' (NNReal.coe_eq_zero.1 h.symm))) α
        have h1 : 0 ≤ 2 * t.r * t.sigt ^ 2 * t.zeta / ((N : ℝ) ^ α * t.zeta + 2 * t.sigt ^ 2) := by
          positivity
        have h2 : c / ε < c / (N : ℝ) ^ α := div_lt_div_of_pos_left hcpos hNpos hN
        have h3 : c / ε = |K| + 1 := by
          rw [hε]; field_simp
        have h4 : K < gS α t N := by
          unfold gS
          rw [← hcdef]
          linarith [le_abs_self K]
        exact_mod_cast h4
    · have hNpos : 0 < (N0 : ℝ) ^ α :=
        Real.rpow_pos_of_pos (lt_of_le_of_ne N0.2 (fun h => hN0 (NNReal.coe_eq_zero.1 h.symm))) α
      have hev : (fun N => ((gS α t N : ℝ) : EReal)) =ᶠ[𝓝 N0] err41 α t .SFT := by
        filter_upwards [isOpen_ne.mem_nhds hN0] with N hN
        rw [err41_SFT_eq', if_neg (fun h => hN h.1)]
      refine ContinuousAt.congr ?_ hev
      refine continuous_coe_real_ereal.continuousAt.comp (f := fun N => gS α t N) ?_
      unfold gS
      exact ContinuousAt.add (ContinuousAt.div (by fun_prop)
          (by fun_prop (disch := exact Or.inr hα.le)) (hden1 N0))
        (ContinuousAt.div (by fun_prop) (by fun_prop (disch := exact Or.inr hα.le)) hNpos.ne')

lemma err41_meas (α : ℝ) (a : Alg) :
    Measurable (fun q : UserType × ℝ≥0 => err41 α q.1 a q.2) := by
  have hr : Measurable (fun q : UserType × ℝ≥0 => (q.2 : ℝ) ^ α) :=
    (measurable_snd.coe_nnreal_real).pow_const α
  cases a with
  | ICL =>
    show Measurable (fun q : UserType × ℝ≥0 => ((gI α q.1 q.2 : ℝ) : EReal))
    refine measurable_coe_real_ereal.comp ?_
    unfold gI
    fun_prop
  | SFT =>
    show Measurable (fun q : UserType × ℝ≥0 =>
      if q.2 = 0 ∧ q.1.r < q.1.d then (⊤ : EReal) else ((gS α q.1 q.2 : ℝ) : EReal))
    refine Measurable.ite ?_ measurable_const (measurable_coe_real_ereal.comp ?_)
    · exact (measurableSet_eq_fun measurable_snd measurable_const).inter
        (measurableSet_lt (f := fun q : UserType × ℝ≥0 => q.1.r) (g := fun q => q.1.d)
          (by fun_prop) (by fun_prop))
    · unfold gS
      fun_prop

theorem good41 {α : ℝ} (hα : 0 < α) (S : Set UserType) (hS : ∀ t ∈ S, IsFeasibleType t) (M : ℝ)
    (hM : ∀ t ∈ S, E0 t ≤ M) : Exist.Good (err41 α) S M where
  nonneg t ht a N := err41_nonneg α t (hS t ht) a N
  cont t ht a := by
    cases a with
    | ICL => exact err41_ICL_cont hα t (hS t ht)
    | SFT => exact err41_SFT_cont hα t (hS t ht)
  icl0 t ht := by rw [err41_ICL_zero α hα]; exact_mod_cast hM t ht
  meas a := err41_meas α a

end SFTvsICL

namespace SFTvsICL
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The errors (4.1) are never `⊥`: they are `⊤` or a real number. -/
lemma err41_cases (α : ℝ) (t : UserType) (a : Alg) (N : ℝ≥0) :
    err41 α t a N = ⊤ ∨ ∃ e : ℝ, err41 α t a N = (e : EReal) := by
  cases a with
  | ICL => exact Or.inr ⟨_, rfl⟩
  | SFT =>
    simp only [err41]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩

/-- Revealed preference: a best response at the lower per-unit cost `H₁ = p₁ + h(R₁)` demands at
least as much compute as a best response at the higher cost `H₂ = p₂ + h(R₂)`. -/
lemma demand_anti (α : ℝ) (T : Measure UserType) (RI RS p₁ p₂ : ℝ) (h : ℝ≥0 → ℝ)
    (menu : Set Alg) (hmenu : Alg.ICL ∈ menu) (R₁ R₂ : ℝ≥0) (hH : p₁ + h R₁ < p₂ + h R₂)
    (t : UserType) (x y : Action) (hx : x ∈ (game41 α T RI RS p₁ h menu).BR t R₁)
    (hy : y ∈ (game41 α T RI RS p₂ h menu).BR t R₂) :
    rates RI RS y.1 * (y.2 : ℝ) ≤ rates RI RS x.1 * (x.2 : ℝ) := by
  obtain ⟨hxm, hx⟩ := hx
  obtain ⟨hym, hy⟩ := hy
  have h1 := hx y hym
  have h2 := hy x hxm
  have h3 := hx (Alg.ICL, 0) hmenu
  have h4 := hy (Alg.ICL, 0) hmenu
  simp only [LSCG.cost, game41] at h1 h2 h3 h4
  -- both errors are finite
  have fin : ∀ z : Action, ∀ q : ℝ, err41 α t z.1 z.2 + (q : EReal) ≤
      err41 α t Alg.ICL 0 + (((rates RI RS Alg.ICL * ((0 : ℝ≥0) : ℝ) * (p₁ + h R₁)) : ℝ) : EReal) ∨
      err41 α t z.1 z.2 + (q : EReal) ≤
      err41 α t Alg.ICL 0 + (((rates RI RS Alg.ICL * ((0 : ℝ≥0) : ℝ) * (p₂ + h R₂)) : ℝ) : EReal) →
      ∃ e : ℝ, err41 α t z.1 z.2 = (e : EReal) := by
    intro z q hz
    rcases err41_cases α t z.1 z.2 with he | he
    · exfalso
      rw [he, EReal.top_add_coe] at hz
      simp only [err41, NNReal.coe_zero, mul_zero, zero_mul] at hz
      rcases hz with hz | hz <;>
      · rw [top_le_iff, ← EReal.coe_add] at hz
        exact EReal.coe_ne_top _ hz
    · exact he
  obtain ⟨ex, hex⟩ := fin x _ (Or.inl h3)
  obtain ⟨ey, hey⟩ := fin y _ (Or.inr h4)
  rw [hex, hey, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
  nlinarith

/-- Aggregation: if `H₁ < H₂`, the congestion of an equilibrium at `H₂` is at most the congestion
of an equilibrium at `H₁`. -/
lemma cong_anti (α : ℝ) (T : Measure UserType) (RI RS p₁ p₂ : ℝ) (h : ℝ≥0 → ℝ)
    (menu : Set Alg) (hmenu : Alg.ICL ∈ menu) (R₁ R₂ : ℝ≥0) (hH : p₁ + h R₁ < p₂ + h R₂)
    (π₁ π₂ : Kernel UserType Action)
    (h₁ : (game41 α T RI RS p₁ h menu).IsEquilibrium π₁ R₁)
    (h₂ : (game41 α T RI RS p₂ h menu).IsEquilibrium π₂ R₂) : R₂ ≤ R₁ := by
  obtain ⟨hk₁, hb₁, hc₁⟩ := h₁
  obtain ⟨hk₂, hb₂, hc₂⟩ := h₂
  have key : ∀ᵐ t ∂T, ∫⁻ x, ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)) ∂(π₂ t) ≤
      ∫⁻ x, ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)) ∂(π₁ t) := by
    simp only [game41] at hb₁ hb₂
    filter_upwards [hb₁, hb₂] with t ht₁ ht₂
    set c : ℝ≥0∞ := ⨅ x ∈ (game41 α T RI RS p₁ h menu).BR t R₁,
      ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)) with hc
    calc ∫⁻ x, ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)) ∂(π₂ t)
        ≤ ∫⁻ _x, c ∂(π₂ t) := by
          apply lintegral_mono_ae
          filter_upwards [ht₂] with y hy
          apply le_iInf₂
          intro x hx
          exact ENNReal.ofReal_le_ofReal (demand_anti α T RI RS p₁ p₂ h menu hmenu R₁ R₂ hH t x y
            hx hy)
      _ = c := by simp
      _ = ∫⁻ _x, c ∂(π₁ t) := by simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)) ∂(π₁ t) := by
          apply lintegral_mono_ae
          filter_upwards [ht₁] with x hx
          exact iInf₂_le x hx
  have : (game41 α T RI RS p₂ h menu).congestion π₂ ≤
      (game41 α T RI RS p₁ h menu).congestion π₁ := by
    simp only [LSCG.congestion, game41]
    exact lintegral_mono_ae key
  rw [hc₁, hc₂] at this
  exact_mod_cast this

end SFTvsICL

open SFTvsICL MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set UserType)
    (T : Measure UserType) (hS : IsTypeSpace S T) (RI RS p : ℝ) (hRI : 0 < RI) (hRS : RI < RS)
    (hp : 0 < p) (h : ℝ≥0 → ℝ) (hh : IsRegularCongestion h) :
    (Continuous h → ∃ (π : Kernel UserType Action) (R : ℝ≥0),
        (game41 α T RI RS p h Set.univ).IsEquilibrium π R) ∧
    (∀ (π₁ π₂ : Kernel UserType Action) (R₁ R₂ : ℝ≥0),
        (game41 α T RI RS p h Set.univ).IsEquilibrium π₁ R₁ →
        (game41 α T RI RS p h Set.univ).IsEquilibrium π₂ R₂ → R₁ = R₂) := by
  refine ⟨fun hc => ?_, fun π₁ π₂ R₁ R₂ h₁ h₂ => ?_⟩
  · obtain ⟨hcomp, hfeas, hprob, hTS⟩ := hS
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (E0_continuousOn S hfeas)
    have hgood := good41 hα S hfeas (max M 0)
      (fun t ht => (le_abs_self _).trans ((hM t ht).trans (le_max_left _ _)))
    exact Exist.exists_eq hgood hRI (hRI.trans hRS) hcomp.isClosed.measurableSet
      (le_max_right _ _) T hTS p hp h hh.1 hh.2.1 hc
  · rcases lt_trichotomy R₁ R₂ with hl | he | hg
    · have hH : p + h R₁ < p + h R₂ := by linarith [hh.2.1 hl]
      exact absurd (cong_anti α T RI RS p p h Set.univ (Set.mem_univ _) R₁ R₂ hH π₁ π₂ h₁ h₂)
        (not_le.2 hl)
    · exact he
    · have hH : p + h R₂ < p + h R₁ := by linarith [hh.2.1 hg]
      exact absurd (cong_anti α T RI RS p p h Set.univ (Set.mem_univ _) R₂ R₁ hH π₂ π₁ h₂ h₁)
        (not_le.2 hg)
