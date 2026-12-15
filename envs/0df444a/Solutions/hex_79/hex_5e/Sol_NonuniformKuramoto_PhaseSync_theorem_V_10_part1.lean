-- Prove2me | solution 1 for NonuniformKuramoto.PhaseSync.theorem_V_10_part1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:35:51.897842+00:00
-- url     : https://prove2.me/submissions/6167411b-bb68-417c-b095-c000154622b4

import Mathlib
import Definitions.hex_d2.hex_d0.Def_NonuniformKuramoto_CondI_Model

namespace KurE4

open Set Filter Topology

/-- right-derivative on `[0,∞)` gives monotonicity. -/
lemma mono_of_rderiv {f f' : ℝ → ℝ} (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hnn : ∀ t ∈ Ioo a b, 0 ≤ f' t) : f a ≤ f b := by
  have hc : ContinuousOn f (Icc a b) := fun t ht =>
    ((hd t (ha.trans ht.1)).continuousWithinAt).mono (fun s hs => ha.trans hs.1)
  have hm : MonotoneOn f (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc a b) hc ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx ⊢
      exact (hd x (ha.trans hx.1.le)).mono (fun s hs => ha.trans hs.1.le)
    · intro x hx
      rw [interior_Icc] at hx
      exact hnn x hx
  exact hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- Gronwall-type lower bound. -/
lemma gron {z z' : ℝ → ℝ} (hd : ∀ t, 0 ≤ t → HasDerivWithinAt z (z' t) (Ici 0) t)
    {a b A β : ℝ} (ha : 0 ≤ a) (hA : 0 < A)
    (hz : ∀ t ∈ Icc a b, β - A * z t ≤ z' t) :
    ∀ t ∈ Icc a b, Real.exp (-A * (t - a)) * z a + β / A * (1 - Real.exp (-A * (t - a))) ≤ z t := by
  intro t ht
  set v : ℝ → ℝ := fun s => Real.exp (A * (s - a)) * (z s - β / A) with hv
  have hvd : ∀ s, 0 ≤ s → HasDerivWithinAt v
      (Real.exp (A * (s - a)) * (A * (z s - β / A) + z' s)) (Ici 0) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => Real.exp (A * (s - a))) (Real.exp (A * (s - a)) * A) s := by
      have := ((hasDerivAt_id s).sub_const a).const_mul A
      simpa using this.exp
    have h2 := (h1.hasDerivWithinAt (s := Ici 0)).mul ((hd s hs).sub_const (β / A))
    exact h2.congr_deriv (by ring)
  have key := mono_of_rderiv hvd ha ht.1 (b := t) (by
    intro s hs
    have := hz s ⟨hs.1.le.trans' le_rfl, by linarith [hs.2, ht.2]⟩
    refine mul_nonneg (Real.exp_pos _).le ?_
    have : β - A * z s ≤ z' s := hz s ⟨hs.1.le, by linarith [hs.2, ht.2]⟩
    have hAz : A * (z s - β / A) = A * z s - β := by field_simp
    rw [hAz]; linarith)
  simp only [hv, sub_self, mul_zero, Real.exp_zero, one_mul] at key
  have e1 : Real.exp (A * (t - a)) * Real.exp (-A * (t - a)) = 1 := by
    rw [← Real.exp_add]; have : A * (t - a) + -A * (t - a) = 0 := by ring
    rw [this]; simp
  have hk : z a - β / A ≤ Real.exp (A * (t - a)) * (z t - β / A) := key
  have h3 := mul_le_mul_of_nonneg_left hk (Real.exp_pos (-A * (t - a))).le
  have h4 : Real.exp (-A * (t - a)) * (Real.exp (A * (t - a)) * (z t - β / A)) = z t - β / A := by
    rw [← mul_assoc, mul_comm (Real.exp (-A * (t - a))), e1, one_mul]
  nlinarith [h3, h4]


variable {n : ℕ}

/-- the reduced system -/
def Sys (D : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => x s i)
    (-(∑ j, P i j * Real.sin (x t i - x t j)) / D i) (Ici 0) t

lemma Sys.neg {D : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {x : ℝ → Fin n → ℝ} (h : Sys D P x) :
    Sys D P (fun t i => - x t i) := by
  intro t ht i
  have := (h t ht i).neg
  refine this.congr_deriv ?_
  have : ∑ j, P i j * Real.sin (-x t i - -x t j) = -∑ j, P i j * Real.sin (x t i - x t j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : -x t i - -x t j = -(x t i - x t j) := by ring
    rw [this, Real.sin_neg]; ring
  rw [this]; ring

lemma upper_step {D : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {y : ℝ → Fin n → ℝ}
    (hy : Sys D P y) (hD : ∀ i, 0 < D i) (hP : ∀ i j, 0 ≤ P i j) {x0 : ℝ} (hx0 : 0 ≤ x0)
    (c ε : ℝ) (hε : 0 < ε) (h : ∀ i, y x0 i ≤ c + ε * x0)
    (hsin : ∀ i j, y x0 i = c + ε * x0 → 0 ≤ Real.sin (y x0 i - y x0 j)) :
    ∀ᶠ s in 𝓝[>] x0, ∀ i, y s i ≤ c + ε * s := by
  refine Filter.eventually_all.2 fun i => ?_
  have hd : HasDerivWithinAt (fun s => y s i - (c + ε * s))
      (-(∑ j, P i j * Real.sin (y x0 i - y x0 j)) / D i - ε) (Ici 0) x0 := by
    have h2 : HasDerivWithinAt (fun s : ℝ => c + ε * s) ε (Ici 0) x0 := by
      simpa using ((hasDerivAt_id x0).const_mul ε).const_add c |>.hasDerivWithinAt
    exact (hy x0 hx0 i).sub h2
  have hsub : Ioi x0 ⊆ Ici 0 := fun s hs => hx0.trans (le_of_lt hs)
  rcases (h i).lt_or_eq with hlt | heq
  · have hc : ContinuousWithinAt (fun s => y s i - (c + ε * s)) (Ioi x0) x0 :=
      hd.continuousWithinAt.mono hsub
    have hlt' : y x0 i - (c + ε * x0) < 0 := by linarith
    filter_upwards [hc.tendsto.eventually (gt_mem_nhds hlt')] with s hs
    linarith
  · have hneg : -(∑ j, P i j * Real.sin (y x0 i - y x0 j)) / D i - ε < 0 := by
      have hs : 0 ≤ ∑ j, P i j * Real.sin (y x0 i - y x0 j) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hP i j) (hsin i j heq)
      have : -(∑ j, P i j * Real.sin (y x0 i - y x0 j)) / D i ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (hD i).le
      linarith
    have hsl := ((hasDerivWithinAt_iff_tendsto_slope' ((fun h : x0 ∈ Ioi x0 => lt_irrefl x0 h))).1
      (hd.mono hsub))
    filter_upwards [hsl.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with s hs hs0
    have hs0 : x0 < s := hs0
    rw [slope_def_field] at hs
    have h0 : y x0 i - (c + ε * x0) = 0 := by linarith
    rw [h0] at hs
    have : y s i - (c + ε * s) < 0 := by
      by_contra hcon
      push Not at hcon
      have : 0 ≤ (y s i - (c + ε * s) - 0) / (s - x0) := div_nonneg (by linarith) (by linarith)
      linarith
    linarith


lemma inv_eps {D : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {y : ℝ → Fin n → ℝ}
    (hy : Sys D P y) (hD : ∀ i, 0 < D i) (hP : ∀ i j, 0 ≤ P i j) {t0 : ℝ} (ht0 : 0 ≤ t0)
    {b B : ℝ} (h0 : ∀ i, b ≤ y t0 i ∧ y t0 i ≤ B) {t1 : ℝ} (ht1 : t0 ≤ t1) {ε : ℝ} (hε : 0 < ε)
    (hW : B - b + 2 * ε * (t1 - t0) < Real.pi) :
    ∀ i, b - ε * (t1 - t0) ≤ y t1 i ∧ y t1 i ≤ B + ε * (t1 - t0) := by
  set S : Set ℝ := {s | ∀ i, b - ε * (s - t0) ≤ y s i ∧ y s i ≤ B + ε * (s - t0)} with hS
  have hcont : ContinuousOn (fun s => (fun i => y s i)) (Icc t0 t1) := by
    refine continuousOn_pi.2 fun i => ?_
    intro s hs
    exact ((hy s (ht0.trans hs.1) i).continuousWithinAt).mono (fun r hr => ht0.trans hr.1)
  have hcl : IsClosed (S ∩ Icc t0 t1) := by
    have e : S ∩ Icc t0 t1 = (⋂ i, (Icc t0 t1 ∩ (fun s => y s i - (B + ε * (s - t0))) ⁻¹' Iic 0)) ∩
        (⋂ i, (Icc t0 t1 ∩ (fun s => (b - ε * (s - t0)) - y s i) ⁻¹' Iic 0)) ∩ Icc t0 t1 := by
      ext s
      simp only [hS, mem_inter_iff, mem_setOf_eq, mem_iInter, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun i => ⟨h2, by linarith [(h1 i).2]⟩, fun i => ⟨h2, by linarith [(h1 i).1]⟩⟩, h2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨fun i => ⟨by linarith [(h2 i).2], by linarith [(h1 i).2]⟩, h3⟩
    rw [e]
    have hci : ∀ i, ContinuousOn (fun s => y s i) (Icc t0 t1) := fun i => by
      intro s hs
      exact ((hy s (ht0.trans hs.1) i).continuousWithinAt).mono (fun r hr => ht0.trans hr.1)
    refine IsClosed.inter (IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_iInter fun i => ?_))
      isClosed_Icc
    · exact ContinuousOn.preimage_isClosed_of_isClosed
        (((hci i).sub (by fun_prop)) : ContinuousOn (fun s => y s i - (B + ε * (s - t0))) _)
        isClosed_Icc isClosed_Iic
    · exact ContinuousOn.preimage_isClosed_of_isClosed
        ((ContinuousOn.sub (by fun_prop) (hci i)) : ContinuousOn
          (fun s => (b - ε * (s - t0)) - y s i) _) isClosed_Icc isClosed_Iic
  have hsub := IsClosed.Icc_subset_of_forall_mem_nhdsWithin hcl (a := t0) (b := t1)
    (by intro i; simp only [sub_self, mul_zero, sub_zero, add_zero]; exact h0 i) (by
      intro x0 hx0
      obtain ⟨hxS, hx1, hx2⟩ := hx0
      have hx0n : 0 ≤ x0 := ht0.trans hx1
      have hsin1 : ∀ i j, y x0 i = (B - ε * t0) + ε * x0 → 0 ≤ Real.sin (y x0 i - y x0 j) := by
        intro i j hij
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · have := (hxS j).2; nlinarith
        · have := (hxS j).1; nlinarith
      have hsin2 : ∀ i j, (fun t i => - y t i) x0 i = (-b - ε * t0) + ε * x0 →
          0 ≤ Real.sin ((fun t i => - y t i) x0 i - (fun t i => - y t i) x0 j) := by
        intro i j hij
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · have := (hxS j).1; nlinarith
        · have := (hxS j).2; nlinarith
      have e1 := upper_step hy hD hP hx0n (B - ε * t0) ε hε
        (fun i => by have := (hxS i).2; nlinarith) hsin1
      have e2 := upper_step hy.neg hD hP hx0n (-b - ε * t0) ε hε
        (fun i => by have := (hxS i).1; nlinarith) hsin2
      filter_upwards [e1, e2] with s h1 h2 i
      have := h2 i
      constructor <;> nlinarith [h1 i])
  exact hsub ⟨ht1, le_rfl⟩

lemma invariant {D : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {y : ℝ → Fin n → ℝ}
    (hy : Sys D P y) (hD : ∀ i, 0 < D i) (hP : ∀ i j, 0 ≤ P i j) {t0 : ℝ} (ht0 : 0 ≤ t0)
    {b B : ℝ} (hW : B - b < Real.pi) (h0 : ∀ i, b ≤ y t0 i ∧ y t0 i ≤ B) :
    ∀ t, t0 ≤ t → ∀ i, b ≤ y t i ∧ y t i ≤ B := by
  intro t ht i
  have hgap : 0 < Real.pi - (B - b) := by linarith
  have key : ∀ ε : ℝ, 0 < ε → b - ε * (t - t0) ≤ y t i ∧ y t i ≤ B + ε * (t - t0) := by
    intro ε hε
    set ε' := min ε ((Real.pi - (B - b)) / (2 * (t - t0 + 1))) with hε'
    have hpos : 0 < (Real.pi - (B - b)) / (2 * (t - t0 + 1)) := by
      apply div_pos hgap; linarith
    have hε'pos : 0 < ε' := lt_min hε hpos
    have hle : ε' ≤ (Real.pi - (B - b)) / (2 * (t - t0 + 1)) := min_le_right _ _
    have hW' : B - b + 2 * ε' * (t - t0) < Real.pi := by
      have h1 : ε' * (2 * (t - t0 + 1)) ≤ Real.pi - (B - b) := by
        rwa [le_div_iff₀ (by linarith)] at hle
      nlinarith
    have := inv_eps hy hD hP ht0 h0 ht hε'pos hW' i
    have hε'le : ε' ≤ ε := min_le_left _ _
    have : 0 ≤ t - t0 := by linarith
    constructor <;> nlinarith [this, (inv_eps hy hD hP ht0 h0 (by linarith) hε'pos hW' i)]
  constructor
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have := (key (ε / (t - t0 + 1)) (by apply div_pos hε; linarith)).1
    have e : ε / (t - t0 + 1) * (t - t0) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have := (key (ε / (t - t0 + 1)) (by apply div_pos hε; linarith)).2
    have e : ε / (t - t0 + 1) * (t - t0) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith


lemma sin_lb {g : ℝ} (hg : 0 < g) (hgπ : g < Real.pi) {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ g) :
    Real.sin g / g * u ≤ Real.sin u := by
  have hc := strictConcaveOn_sin_Icc.concaveOn
  have := hc.2 (⟨hg.le, hgπ.le⟩ : g ∈ Icc 0 Real.pi) (⟨le_rfl, Real.pi_pos.le⟩ : (0:ℝ) ∈ Icc 0 Real.pi)
    (div_nonneg h0 hg.le) (by rw [sub_nonneg, div_le_one hg]; exact hu : (0:ℝ) ≤ 1 - u / g)
    (by ring : u / g + (1 - u / g) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.sin_zero] at this
  have e : u / g * g = u := by field_simp
  rw [e] at this
  calc Real.sin g / g * u = u / g * Real.sin g := by ring
    _ ≤ _ := this

lemma s_pos {g : ℝ} (hg : 0 < g) (hgπ : g < Real.pi) : 0 < Real.sin g / g :=
  div_pos (Real.sin_pos_of_pos_of_lt_pi hg hgπ) hg

lemma s_le_one {g : ℝ} (hg : 0 < g) : Real.sin g / g ≤ 1 := by
  rw [div_le_one hg]; exact Real.sin_le hg.le

lemma sin_key {g : ℝ} (hg : 0 < g) (hgπ : g < Real.pi) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : |w - v| ≤ g) : Real.sin g / g * w - v ≤ Real.sin (w - v) := by
  have hs1 := s_le_one hg
  have hs0 := (s_pos hg hgπ).le
  rcases le_total v w with hvw | hwv
  · have := sin_lb hg hgπ (sub_nonneg.2 hvw) (by rw [abs_of_nonneg (sub_nonneg.2 hvw)] at h; exact h)
    nlinarith
  · have h1 : Real.sin (v - w) ≤ v - w := Real.sin_le (sub_nonneg.2 hwv)
    have : Real.sin (w - v) = - Real.sin (v - w) := by rw [← Real.sin_neg]; ring_nf
    nlinarith

lemma zineq {D : Fin n → ℝ} {P : Fin n → Fin n → ℝ} (hD : ∀ i, 0 < D i) (hP : ∀ i j, 0 ≤ P i j)
    {g : ℝ} (hg : 0 < g) (hgπ : g < Real.pi) (A : ℝ) (hA : ∀ i, ∑ j, P i j / D i ≤ A)
    {y : Fin n → ℝ} {B : ℝ} (hB : ∀ j, y j ≤ B) (harc : ∀ i j, |y i - y j| ≤ g) (i j0 : Fin n) :
    Real.sin g / g * P i j0 / D i * (B - y j0) - A * (B - y i) ≤
      (∑ j, P i j * Real.sin (y i - y j)) / D i := by
  have hs0 := (s_pos hg hgπ).le
  have h1 : ∀ j, P i j * (Real.sin g / g * (B - y j) - (B - y i)) ≤ P i j * Real.sin (y i - y j) := by
    intro j
    refine mul_le_mul_of_nonneg_left ?_ (hP i j)
    have := sin_key hg hgπ (v := B - y i) (w := B - y j) (by linarith [hB i]) (by linarith [hB j])
      (by have := harc i j; rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2])
    have e : (B - y j) - (B - y i) = y i - y j := by ring
    rwa [e] at this
  have h2 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h1 j)
  have h3 : P i j0 * (Real.sin g / g * (B - y j0)) ≤ ∑ j, P i j * (Real.sin g / g * (B - y j)) :=
    Finset.single_le_sum (f := fun j => P i j * (Real.sin g / g * (B - y j)))
      (fun j _ => mul_nonneg (hP i j) (mul_nonneg hs0 (by linarith [hB j]))) (Finset.mem_univ j0)
  have h4 : ∑ j, P i j * (Real.sin g / g * (B - y j) - (B - y i)) =
      ∑ j, P i j * (Real.sin g / g * (B - y j)) - (∑ j, P i j) * (B - y i) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hAi : (∑ j, P i j) / D i ≤ A := by
    rw [Finset.sum_div]; exact hA i
  have hz : 0 ≤ B - y i := by linarith [hB i]
  have h5 : (∑ j, P i j) * (B - y i) / D i ≤ A * (B - y i) := by
    rw [mul_comm, mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right hAi hz
  rw [le_div_iff₀ (hD i)]
  have h6 : (Real.sin g / g * P i j0 / D i * (B - y j0) - A * (B - y i)) * D i =
      P i j0 * (Real.sin g / g * (B - y j0)) - A * D i * (B - y i) := by
    have := (hD i).ne'
    have := hg.ne'
    field_simp
  rw [h6]
  have h7 : (∑ j, P i j) * (B - y i) ≤ A * D i * (B - y i) := by
    rw [div_le_iff₀ (hD i)] at hAi
    exact mul_le_mul_of_nonneg_right hAi hz
  linarith

lemma zder {D : Fin n → ℝ} {P : Fin n → Fin n → ℝ} {y : ℝ → Fin n → ℝ} (hy : Sys D P y) (B : ℝ)
    (i : Fin n) : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => B - y s i)
      ((∑ j, P i j * Real.sin (y t i - y t j)) / D i) (Ici 0) t := by
  intro t ht
  have := (hasDerivWithinAt_const t (Ici 0) B).sub (hy t ht i)
  refine this.congr_deriv ?_
  ring


section cas
variable {D : Fin n → ℝ} {P : Fin n → Fin n → ℝ}

lemma decay (hD : ∀ i, 0 < D i) (hP : ∀ i j, 0 ≤ P i j)
    {g : ℝ} (hg : 0 < g) (hgπ : g < Real.pi) (A : ℝ) (hA0 : 0 < A) (hA : ∀ i, ∑ j, P i j / D i ≤ A)
    {y : ℝ → Fin n → ℝ} (hy : Sys D P y) (harc : ∀ t, 0 ≤ t → ∀ i j, |y t i - y t j| ≤ g)
    {t0 : ℝ} (ht0 : 0 ≤ t0) {B : ℝ} (hB : ∀ t, t0 ≤ t → ∀ j, y t j ≤ B) (i : Fin n) :
    ∀ t, t0 ≤ t → Real.exp (-A * (t - t0)) * (B - y t0 i) ≤ B - y t i := by
  intro t ht
  have := gron (zder hy B i) (a := t0) (b := t) (A := A) (β := 0) ht0 hA0 (by
    intro u hu
    have h := zineq hD hP hg hgπ A hA (y := y u) (B := B) (fun j => hB u hu.1 j)
      (harc u (ht0.trans hu.1)) i i
    have : 0 ≤ Real.sin g / g * P i i / D i * (B - y u i) :=
      mul_nonneg (div_nonneg (mul_nonneg (s_pos hg hgπ).le (hP i i)) (hD i).le)
        (by linarith [hB u hu.1 i])
    linarith) t ⟨ht, le_rfl⟩
  simpa using this

lemma cascade (hD : ∀ i, 0 < D i) (hP : ∀ i j, 0 ≤ P i j)
    {g : ℝ} (hg : 0 < g) (hgπ : g < Real.pi) (A : ℝ) (hA0 : 0 < A) (hA : ∀ i, ∑ j, P i j / D i ≤ A)
    {k : Fin n} (hk : ∀ i, Relation.ReflTransGen (fun a b => 0 < P a b) i k) :
    ∀ i, ∃ q m : ℝ, 0 < q ∧ 0 ≤ m ∧ ∀ y : ℝ → Fin n → ℝ, Sys D P y →
      (∀ t, 0 ≤ t → ∀ i j, |y t i - y t j| ≤ g) → ∀ t0, 0 ≤ t0 → ∀ B : ℝ,
      (∀ t, t0 ≤ t → ∀ j, y t j ≤ B) → ∀ η : ℝ, 0 ≤ η → ∀ e : ℝ,
      (∀ t ∈ Icc t0 e, η ≤ B - y t k) → ∀ t ∈ Icc (t0 + m) e, q * η ≤ B - y t i := by
  intro i
  have hi := hk i
  induction hi using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨1, 0, one_pos, le_rfl, ?_⟩
    intro y hy harc t0 ht0 B hB η hη e hηe t ht
    simpa using hηe t ⟨by simpa using ht.1, ht.2⟩
  | head hab hbc ih =>
    rename_i a c
    obtain ⟨q, m, hq, hm, H⟩ := ih
    have hs := s_pos hg hgπ
    set cc := Real.sin g / g * P a c / D a with hcc
    have hccpos : 0 < cc := div_pos (mul_pos hs hab) (hD a)
    refine ⟨cc * q * ((1 - Real.exp (-A)) / A), m + 1, ?_, by linarith, ?_⟩
    · have : 0 < 1 - Real.exp (-A) := by
        have : Real.exp (-A) < 1 := by exact Real.exp_lt_one_iff.2 (by linarith)
        linarith
      positivity
    intro y hy harc t0 ht0 B hB η hη e hηe t ht
    have hH := H y hy harc t0 ht0 B hB η hη e hηe
    have hgr := gron (zder hy B a) (a := t0 + m) (b := e) (A := A) (β := cc * (q * η))
      (by linarith) hA0 (by
        intro u hu
        have h := zineq hD hP hg hgπ A hA (y := y u) (B := B)
          (fun j => hB u (by linarith [hu.1]) j) (harc u (by linarith [hu.1, ht0])) a c
        have h2 := hH u ⟨hu.1, hu.2⟩
        have : cc * (q * η) ≤ cc * (B - y u c) := mul_le_mul_of_nonneg_left h2 hccpos.le
        simp only [hcc] at this ⊢
        linarith) t ⟨by linarith [ht.1], ht.2⟩
    have hz0 : 0 ≤ B - y (t0 + m) a := by linarith [hB (t0 + m) (by linarith) a]
    have h1 : 0 ≤ Real.exp (-A * (t - (t0 + m))) * (B - y (t0 + m) a) :=
      mul_nonneg (Real.exp_pos _).le hz0
    have h2 : Real.exp (-A * (t - (t0 + m))) ≤ Real.exp (-A) := by
      apply Real.exp_le_exp.2; nlinarith [ht.1]
    have hβ : 0 ≤ cc * (q * η) := by positivity
    have h3 : cc * (q * η) / A * (1 - Real.exp (-A)) ≤
        cc * (q * η) / A * (1 - Real.exp (-A * (t - (t0 + m)))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc cc * q * ((1 - Real.exp (-A)) / A) * η = cc * (q * η) / A * (1 - Real.exp (-A)) := by ring
      _ ≤ _ := h3
      _ ≤ _ := by linarith


lemma contraction (hD : ∀ i, 0 < D i) (hP : ∀ i j, 0 ≤ P i j)
    {g : ℝ} (hg : 0 < g) (hgπ : g < Real.pi) (A : ℝ) (hA0 : 0 < A) (hA : ∀ i, ∑ j, P i j / D i ≤ A)
    {k : Fin n} (hk : ∀ i, Relation.ReflTransGen (fun a b => 0 < P a b) i k) :
    ∃ T θ : ℝ, 0 < T ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ ∀ y : ℝ → Fin n → ℝ, Sys D P y →
      (∀ t, 0 ≤ t → ∀ i j, |y t i - y t j| ≤ g) → ∀ t0, 0 ≤ t0 → ∀ b B : ℝ,
      (∀ i, b ≤ y t0 i ∧ y t0 i ≤ B) → B - b < Real.pi → y t0 k ≤ (b + B) / 2 →
      ∀ i, y (t0 + T) i ≤ B - θ * (B - b) := by
  haveI : Nonempty (Fin n) := ⟨k⟩
  have hc := cascade hD hP hg hgπ A hA0 hA hk
  choose q m hq hm H using hc
  set q0 := Finset.univ.inf' Finset.univ_nonempty q with hq0
  have hq0pos : 0 < q0 := (Finset.lt_inf'_iff _).2 fun i _ => hq i
  have hq0le : ∀ i, q0 ≤ q i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  set T := 1 + ∑ i, m i with hT
  have hTpos : 0 < T := by
    have : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => hm i
    linarith
  have hmT : ∀ i, m i ≤ T := fun i => by
    have : m i ≤ ∑ i, m i := Finset.single_le_sum (f := m) (fun i _ => hm i) (Finset.mem_univ i)
    linarith
  set θ0 := q0 * Real.exp (-A * T) / 2 with hθ0
  have hθ0pos : 0 < θ0 := by positivity
  refine ⟨T, min θ0 (1 / 2), hTpos, lt_min hθ0pos (by norm_num), min_le_right _ _, ?_⟩
  intro y hy harc t0 ht0 b B h0 hW hk0 i
  have hB := invariant hy hD hP ht0 hW h0
  have hBb : 0 ≤ B - b := by linarith [(h0 k).1, (h0 k).2]
  have hdk := decay hD hP hg hgπ A hA0 hA hy harc ht0 (fun t ht j => (hB t ht j).2) k
  set η := Real.exp (-A * T) * ((B - b) / 2) with hη
  have hη0 : 0 ≤ η := by positivity
  have hηk : ∀ t ∈ Icc t0 (t0 + T), η ≤ B - y t k := by
    intro t ht
    have h1 := hdk t ht.1
    have h2 : Real.exp (-A * T) ≤ Real.exp (-A * (t - t0)) := by
      apply Real.exp_le_exp.2; nlinarith [ht.2, ht.1]
    have h3 : (B - b) / 2 ≤ B - y t0 k := by linarith
    calc η = Real.exp (-A * T) * ((B - b) / 2) := rfl
      _ ≤ Real.exp (-A * (t - t0)) * (B - y t0 k) :=
        mul_le_mul h2 h3 (by positivity) (Real.exp_pos _).le
      _ ≤ _ := h1
  have hfin := H i y hy harc t0 ht0 B (fun t ht j => (hB t ht j).2) η hη0 (t0 + T) hηk (t0 + T)
    ⟨by linarith [hmT i], le_rfl⟩
  have h4 : q0 * η ≤ q i * η := mul_le_mul_of_nonneg_right (hq0le i) hη0
  have h5 : θ0 * (B - b) = q0 * η := by simp only [hθ0, hη]; ring
  have h6 : min θ0 (1 / 2) * (B - b) ≤ θ0 * (B - b) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hBb
  linarith

end cas

theorem core {D : Fin n → ℝ} {P : Fin n → Fin n → ℝ} (hD : ∀ i, 0 < D i) (hP : ∀ i j, 0 ≤ P i j)
    {k : Fin n} (hk : ∀ i, Relation.ReflTransGen (fun a b => 0 < P a b) i k)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγπ : γ < Real.pi) {x : ℝ → Fin n → ℝ} (hx : Sys D P x)
    (h0 : ∀ i j, x 0 i - x 0 j ≤ γ) :
    ∃ c : ℝ, (∃ i, x 0 i ≤ c) ∧ (∃ i, c ≤ x 0 i) ∧
      ∃ C κ : ℝ, 0 < κ ∧ ∀ t : ℝ, 0 ≤ t → ∀ i, |x t i - c| ≤ C * Real.exp (-κ * t) := by
  haveI : Nonempty (Fin n) := ⟨k⟩
  set g := (γ + Real.pi) / 2 with hg
  have hg0 : 0 < g := by have := Real.pi_pos; rw [hg]; linarith
  have hgπ : g < Real.pi := by have := Real.pi_pos; rw [hg]; linarith
  have hγg : γ ≤ g := by have := Real.pi_pos; rw [hg]; linarith
  set A : ℝ := (∑ i, ∑ j, P i j / D i) + 1 with hA
  have hAi : ∀ i, ∑ j, P i j / D i ≤ A := by
    intro i
    have : ∑ j, P i j / D i ≤ ∑ i, ∑ j, P i j / D i :=
      Finset.single_le_sum (f := fun i => ∑ j, P i j / D i)
        (fun i _ => Finset.sum_nonneg fun j _ => div_nonneg (hP i j) (hD i).le) (Finset.mem_univ i)
    rw [hA]; linarith
  have hA0 : 0 < A := by
    have : 0 ≤ ∑ i, ∑ j, P i j / D i :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => div_nonneg (hP i j) (hD i).le
    rw [hA]; linarith
  obtain ⟨imin, himin⟩ := Finite.exists_min (fun i => x 0 i)
  obtain ⟨imax, himax⟩ := Finite.exists_max (fun i => x 0 i)
  set b0 := x 0 imin with hb0
  set B0 := x 0 imax with hB0
  have hW0 : B0 - b0 ≤ γ := h0 imax imin
  have hmem0 : ∀ i, b0 ≤ x 0 i ∧ x 0 i ≤ B0 := fun i => ⟨himin i, himax i⟩
  have hW0nn : 0 ≤ B0 - b0 := by linarith [hmem0 imin, hmem0 imax, (hmem0 imin).1]
  have hinv0 := invariant hx hD hP le_rfl (by linarith : B0 - b0 < Real.pi) hmem0
  have harcx : ∀ t, 0 ≤ t → ∀ i j, |x t i - x t j| ≤ g := by
    intro t ht i j
    have h1 := hinv0 t ht i
    have h2 := hinv0 t ht j
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have harcn : ∀ t, 0 ≤ t → ∀ i j, |(fun t i => - x t i) t i - (fun t i => - x t i) t j| ≤ g := by
    intro t ht i j
    have := harcx t ht j i
    simp only
    rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]
  obtain ⟨T, θ, hT, hθ, hθ2, hcon⟩ := contraction hD hP hg0 hgπ A hA0 hAi hk
  set ρ := 1 - θ with hρ
  have hρ1 : ρ < 1 := by linarith
  have hρ0 : 0 < ρ := by linarith
  -- one contraction step
  have step : ∀ t0, 0 ≤ t0 → ∀ b B : ℝ, (∀ i, b ≤ x t0 i ∧ x t0 i ≤ B) → B - b < Real.pi →
      ∃ b' B' : ℝ, B' - b' ≤ ρ * (B - b) ∧ ∀ t, t0 + T ≤ t → ∀ i, b' ≤ x t i ∧ x t i ≤ B' := by
    intro t0 ht0 b B hmem hW
    have hBb : 0 ≤ B - b := by linarith [(hmem k).1, (hmem k).2]
    have hB := invariant hx hD hP ht0 hW hmem
    rcases le_total (x t0 k) ((b + B) / 2) with hc | hc
    · have := hcon x hx harcx t0 ht0 b B hmem hW hc
      refine ⟨b, B - θ * (B - b), by rw [hρ]; nlinarith, ?_⟩
      have hmem' : ∀ i, b ≤ x (t0 + T) i ∧ x (t0 + T) i ≤ B - θ * (B - b) := fun i =>
        ⟨(hB (t0 + T) (by linarith) i).1, this i⟩
      exact invariant hx hD hP (by linarith) (by nlinarith) hmem'
    · have hmem1 : ∀ i, -B ≤ (fun t i => - x t i) t0 i ∧ (fun t i => - x t i) t0 i ≤ -b :=
        fun i => ⟨by linarith [(hmem i).2], by linarith [(hmem i).1]⟩
      have := hcon (fun t i => - x t i) hx.neg harcn t0 ht0 (-B) (-b) hmem1 (by linarith)
        (by show -x t0 k ≤ (-B + -b) / 2; linarith)
      refine ⟨b + θ * (B - b), B, by rw [hρ]; nlinarith, ?_⟩
      have hmem' : ∀ i, b + θ * (B - b) ≤ x (t0 + T) i ∧ x (t0 + T) i ≤ B := fun i =>
        ⟨by have := this i; nlinarith, (hB (t0 + T) (by linarith) i).2⟩
      exact invariant hx hD hP (by linarith) (by nlinarith) hmem'
  have hρpow : ∀ j : ℕ, ρ ^ j ≤ 1 := fun j => pow_le_one₀ hρ0.le hρ1.le
  have seq : ∀ j : ℕ, ∃ b B : ℝ, B - b ≤ ρ ^ j * (B0 - b0) ∧
      ∀ t, (j : ℝ) * T ≤ t → ∀ i, b ≤ x t i ∧ x t i ≤ B := by
    intro j
    induction j with
    | zero =>
      refine ⟨b0, B0, by simp, ?_⟩
      intro t ht i
      exact hinv0 t (by simpa using ht) i
    | succ j ih =>
      obtain ⟨b, B, hw, hm⟩ := ih
      have hjT : 0 ≤ (j : ℝ) * T := by positivity
      have hWπ : B - b < Real.pi := by
        have : ρ ^ j * (B0 - b0) ≤ B0 - b0 := by
          calc ρ ^ j * (B0 - b0) ≤ 1 * (B0 - b0) := mul_le_mul_of_nonneg_right (hρpow j) hW0nn
            _ = _ := one_mul _
        linarith
      obtain ⟨b', B', hw', hm'⟩ := step ((j : ℝ) * T) hjT b B (fun i => hm _ le_rfl i) hWπ
      refine ⟨b', B', ?_, ?_⟩
      · calc B' - b' ≤ ρ * (B - b) := hw'
          _ ≤ ρ * (ρ ^ j * (B0 - b0)) := mul_le_mul_of_nonneg_left hw hρ0.le
          _ = ρ ^ (j + 1) * (B0 - b0) := by ring
      · intro t ht i
        exact hm' t (by push_cast at ht; linarith) i
  choose bb BB hwid hmem using seq
  set u : ℕ → ℝ := fun j => x ((j : ℝ) * T) k with hu
  have hu_mem : ∀ j l : ℕ, j ≤ l → bb j ≤ u l ∧ u l ≤ BB j := by
    intro j l hjl
    exact hmem j _ (by exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjl) hT.le) k
  have hcauchy : CauchySeq u := by
    refine cauchySeq_of_le_geometric ρ (B0 - b0) hρ1 (fun j => ?_)
    rw [Real.dist_eq, abs_le]
    have h1 := hu_mem j j le_rfl
    have h2 := hu_mem j (j + 1) (by omega)
    have := hwid j
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hbound : ∀ j : ℕ, ∀ t, (j : ℝ) * T ≤ t → ∀ i, |x t i - c| ≤ ρ ^ j * (B0 - b0) := by
    intro j t ht i
    have hlim : Tendsto (fun l => |x t i - u l|) atTop (𝓝 |x t i - c|) :=
      (tendsto_const_nhds.sub hc).abs
    refine le_of_tendsto hlim (eventually_atTop.2 ⟨j, fun l hl => ?_⟩)
    have h1 := hmem j t ht i
    have h2 := hu_mem j l hl
    have := hwid j
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hc0 : b0 ≤ c ∧ c ≤ B0 := by
    constructor
    · exact ge_of_tendsto hc (Eventually.of_forall fun l => by
        have := hinv0 ((l : ℝ) * T) (by positivity) k; exact this.1)
    · exact le_of_tendsto hc (Eventually.of_forall fun l => by
        have := hinv0 ((l : ℝ) * T) (by positivity) k; exact this.2)
  refine ⟨c, ⟨imin, hc0.1⟩, ⟨imax, hc0.2⟩, (B0 - b0) / ρ, -Real.log ρ / T, ?_, ?_⟩
  · have : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
    exact div_pos (by linarith) hT
  · intro t ht i
    set j := ⌊t / T⌋₊ with hj
    have hjle : (j : ℝ) ≤ t / T := Nat.floor_le (by positivity)
    have hjgt : t / T < j + 1 := Nat.lt_floor_add_one _
    have hjT : (j : ℝ) * T ≤ t := by
      have := (le_div_iff₀ hT).1 hjle; exact this
    refine (hbound j t hjT i).trans ?_
    have hlog : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
    have h1 : ρ ^ j = Real.exp ((j : ℝ) * Real.log ρ) := by
      rw [Real.exp_nat_mul, Real.exp_log hρ0]
    have h2 : (j : ℝ) * Real.log ρ ≤ -(-Real.log ρ / T) * t - Real.log ρ := by
      have : (j : ℝ) * Real.log ρ ≤ (t / T - 1) * Real.log ρ :=
        mul_le_mul_of_nonpos_right (by linarith) hlog.le
      have e : (t / T - 1) * Real.log ρ = -(-Real.log ρ / T) * t - Real.log ρ := by
        field_simp
      nlinarith
    have h3 : ρ ^ j ≤ Real.exp (-(-Real.log ρ / T) * t) / ρ := by
      rw [h1]
      calc Real.exp ((j : ℝ) * Real.log ρ) ≤ Real.exp (-(-Real.log ρ / T) * t - Real.log ρ) :=
            Real.exp_le_exp.2 h2
        _ = Real.exp (-(-Real.log ρ / T) * t) / ρ := by
            rw [Real.exp_sub, Real.exp_log hρ0]
    calc ρ ^ j * (B0 - b0) ≤ Real.exp (-(-Real.log ρ / T) * t) / ρ * (B0 - b0) :=
          mul_le_mul_of_nonneg_right h3 hW0nn
      _ = (B0 - b0) / ρ * Real.exp (-(-Real.log ρ / T) * t) := by ring

end KurE4

open NonuniformKuramoto.CondI in
theorem solution {n : ℕ} (D ω : Fin n → ℝ) (P ϕ : Fin n → Fin n → ℝ) (ωbar : ℝ)
    (hn : 2 ≤ n) (hD : ∀ i, 0 < D i) (hP : ∀ i j, i ≠ j → 0 ≤ P i j)
    (hPii : ∀ i, P i i = 0) (hϕ : ∀ i j, ϕ i j = 0) (hω : ∀ i, ω i / D i = ωbar)
    (hreach : NonuniformKuramoto.CondI.HasGloballyReachableNode P)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγπ : γ < Real.pi)
    (θ : ℝ → Fin n → ℝ) (hsol : NonuniformKuramoto.CondI.IsSolution D ω P ϕ θ) (h0 : NonuniformKuramoto.CondI.ArcClosed γ (θ 0)) :
    ∃ c : ℝ, (∃ i, θ 0 i ≤ c) ∧ (∃ i, c ≤ θ 0 i) ∧
      ∃ C κ : ℝ, 0 < κ ∧ ∀ t : ℝ, 0 ≤ t → ∀ i,
        |θ t i - (c + ωbar * t)| ≤ C * Real.exp (-κ * t) := by
  obtain ⟨k, hk⟩ := hreach
  have hP' : ∀ i j, 0 ≤ P i j := by
    intro i j
    by_cases h : i = j
    · subst h; rw [hPii]
    · exact hP i j h
  have hx : KurE4.Sys D P (fun t i => θ t i - ωbar * t) := by
    intro t ht i
    have h1 := hasDerivWithinAt_pi.1 (hsol t ht) i
    have h2 : HasDerivWithinAt (fun s : ℝ => ωbar * s) ωbar (Set.Ici 0) t := by
      simpa using ((hasDerivAt_id t).const_mul ωbar).hasDerivWithinAt
    refine (h1.sub h2).congr_deriv ?_
    simp only [NonuniformKuramoto.CondI.field, hϕ, add_zero]
    have hDi := (hD i).ne'
    have := hω i
    have e : ω i = ωbar * D i := by field_simp at this; linarith
    have e2 : ∀ j, θ t i - ωbar * t - (θ t j - ωbar * t) = θ t i - θ t j := fun j => by ring
    simp only [e2]
    rw [e]; field_simp; ring
  obtain ⟨c, h1, h2, C, κ, hκ, hb⟩ := KurE4.core hD hP' hk hγ0 hγπ hx (fun i j => by
    have := h0 i j
    simpa using this)
  refine ⟨c, by simpa using h1, by simpa using h2, C, κ, hκ, fun t ht i => ?_⟩
  have := hb t ht i
  have e : θ t i - ωbar * t - c = θ t i - (c + ωbar * t) := by ring
  rwa [e] at this
