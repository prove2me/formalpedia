-- Prove2me | solution 1 for SFTvsICL.theorem_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:23:19.202785+00:00
-- url     : https://prove2.me/submissions/18378e6d-ae28-452d-a084-0082444be32f

import Mathlib
import Definitions.hex_f9.hex_df.Def_SFTvsICL_Homog

namespace SFTvsICL

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Hom

lemma zeta_pos (t : UserType) (ht : IsFeasibleType t) : 0 < t.zeta := by
  obtain ⟨_, _, _, _, _, hm, hp, hτ⟩ := ht
  unfold UserType.zeta
  have : 0 ≤ 2 * t.sigbar ^ 2 / t.piv := by positivity
  nlinarith [sq_nonneg t.m, mul_pos hm hm]

/-- Generic strict minimization of `A/u + k u` over `u ≥ c`, `u > 0`, at `u₀`. -/
lemma min_aux (A k c u0 : ℝ) (hA : 0 ≤ A) (hk : 0 < k) (hu0 : 0 < u0) (hc : c ≤ u0)
    (h1 : A ≤ k * u0 ^ 2) (h2 : c < u0 → k * u0 ^ 2 = A) (u : ℝ) (hu : 0 < u) (hcu : c ≤ u) :
    A / u0 + k * u0 ≤ A / u + k * u ∧ (A / u0 + k * u0 = A / u + k * u → u = u0) := by
  have key : A / u + k * u - (A / u0 + k * u0) = (u - u0) * (k * u * u0 - A) / (u * u0) := by
    field_simp; ring
  have hpos : 0 < u * u0 := mul_pos hu hu0
  rcases lt_trichotomy u u0 with hlt | heq | hgt
  · have e := h2 (lt_of_le_of_lt hcu hlt)
    have : k * u * u0 - A < 0 := by
      have : k * u * u0 < k * u0 * u0 := by
        apply mul_lt_mul_of_pos_right _ hu0; exact mul_lt_mul_of_pos_left hlt hk
      nlinarith
    have hp : 0 < (u - u0) * (k * u * u0 - A) / (u * u0) :=
      div_pos (mul_pos_of_neg_of_neg (by linarith) this) hpos
    constructor
    · linarith
    · intro he; exfalso; linarith
  · subst heq; exact ⟨le_rfl, fun _ => rfl⟩
  · have : 0 < k * u * u0 - A := by
      have : k * u0 * u0 < k * u * u0 := by
        apply mul_lt_mul_of_pos_right _ hu0; exact mul_lt_mul_of_pos_left hgt hk
      nlinarith
    have hp : 0 < (u - u0) * (k * u * u0 - A) / (u * u0) :=
      div_pos (mul_pos (by linarith) this) hpos
    constructor
    · linarith
    · intro he; exfalso; linarith

/-! ### Closed forms (Proposition D.3) -/

variable (t : UserType) (RI RS : ℝ)

noncomputable def kS : ℝ := 2 * t.sigt ^ 2 * t.d
noncomputable def aI : ℝ := 2 * t.sigt ^ 2 * t.r
noncomputable def cI : ℝ := 2 * t.sigt ^ 2 / t.zeta
noncomputable def eI : ℝ := (t.d - t.r) * t.tau

/-- `N_SFT(H) = √(2σ̃²d/(R_SFT H))`. -/
noncomputable def NSf (H : ℝ) : ℝ := Real.sqrt (kS t / (RS * H))
noncomputable def u0 (H : ℝ) : ℝ := max (cI t) (Real.sqrt (aI t / (RI * H)))
/-- `N_ICL(H) = max{0, √(2σ̃²r/(R_ICL H)) − 2σ̃²/ζ}`. -/
noncomputable def NIf (H : ℝ) : ℝ := u0 t RI H - cI t
/-- `Φ_SFT(H)`. -/
noncomputable def PhiSf (H : ℝ) : ℝ := kS t / NSf t RS H + RS * NSf t RS H * H
/-- `Φ_ICL(H)`. -/
noncomputable def PhiIf (H : ℝ) : ℝ :=
  aI t / u0 t RI H + RI * NIf t RI H * H + eI t

variable {t RI RS}

lemma kS_pos (ht : IsFeasibleType t) : 0 < kS t := by
  unfold kS; have := ht.1; have := ht.2.2.2.2.1; positivity
lemma aI_nonneg (ht : IsFeasibleType t) : 0 ≤ aI t := by
  unfold aI; have := ht.2.1; positivity
lemma cI_pos (ht : IsFeasibleType t) : 0 < cI t := by
  unfold cI; have := zeta_pos t ht; have := ht.2.2.2.2.1; positivity
lemma eI_nonneg (ht : IsFeasibleType t) : 0 ≤ eI t := by
  unfold eI; have := ht.2.2.1; have := ht.2.2.2.2.2.2.2; nlinarith

lemma u0_pos (ht : IsFeasibleType t) (H : ℝ) : 0 < u0 t RI H :=
  lt_of_lt_of_le (cI_pos ht) (le_max_left _ _)

lemma NIf_nonneg (H : ℝ) : 0 ≤ NIf t RI H := by
  unfold NIf u0; linarith [le_max_left (cI t) (Real.sqrt (aI t / (RI * H)))]

lemma NSf_pos (ht : IsFeasibleType t) (hRS : 0 < RS) {H : ℝ} (hH : 0 < H) : 0 < NSf t RS H := by
  unfold NSf; have := kS_pos ht; positivity

lemma cost42_SFT_pos (H : ℝ) (N : ℝ≥0) (hN : 0 < N) :
    cost42 t RI RS .SFT H N = ((kS t / N + RS * N * H : ℝ) : EReal) := by
  simp only [cost42, err42, rates, kS]
  rw [if_neg hN.ne', ← EReal.coe_add]

lemma cost42_SFT_zero (ht : IsFeasibleType t) (H : ℝ) :
    cost42 t RI RS .SFT H 0 = ⊤ := by
  have : 0 < t.sigt ^ 2 * t.d := by have := ht.1; have := ht.2.2.2.2.1; positivity
  simp only [cost42, err42, rates, if_pos this, if_true]
  exact EReal.top_add_coe _

lemma cost42_ICL (H : ℝ) (N : ℝ≥0) :
    cost42 t RI RS .ICL H N = ((aI t / (N + cI t) + RI * N * H + eI t : ℝ) : EReal) := by
  simp only [cost42, err42, rates, aI, cI, eI, ← EReal.coe_add]
  congr 1; ring_nf

/-- SFT optimality: the unique minimizer and the minimal value. -/
lemma SFT_min (ht : IsFeasibleType t) (hRS : 0 < RS) {H : ℝ} (hH : 0 < H) (N : ℝ) (hN : 0 < N) :
    PhiSf t RS H ≤ kS t / N + RS * N * H ∧ (PhiSf t RS H = kS t / N + RS * N * H → N = NSf t RS H) := by
  have hk : 0 < RS * H := mul_pos hRS hH
  have hN0 := NSf_pos ht hRS hH
  have hsq : RS * H * NSf t RS H ^ 2 = kS t := by
    unfold NSf; rw [Real.sq_sqrt (by have := kS_pos ht; positivity)]; field_simp
  have := min_aux (kS t) (RS * H) 0 (NSf t RS H) (kS_pos ht).le hk hN0 hN0.le hsq.ge
    (fun _ => hsq) N hN hN.le
  unfold PhiSf
  constructor
  · have := this.1; linarith [show RS * NSf t RS H * H = RS * H * NSf t RS H by ring,
      show RS * N * H = RS * H * N by ring]
  · intro he; apply this.2
    linarith [show RS * NSf t RS H * H = RS * H * NSf t RS H by ring,
      show RS * N * H = RS * H * N by ring]

lemma PhiSf_eq (ht : IsFeasibleType t) (hRS : 0 < RS) {H : ℝ} (hH : 0 < H) :
    PhiSf t RS H = 2 * Real.sqrt (kS t * RS * H) := by
  have hk := kS_pos ht
  unfold PhiSf NSf
  have h1 : 0 < kS t / (RS * H) := by positivity
  have hs := Real.sqrt_pos.mpr h1
  have e : Real.sqrt (kS t * RS * H) = RS * H * Real.sqrt (kS t / (RS * H)) := by
    rw [show kS t * RS * H = (RS * H) ^ 2 * (kS t / (RS * H)) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [e]
  have : kS t / Real.sqrt (kS t / (RS * H)) = RS * H * Real.sqrt (kS t / (RS * H)) := by
    rw [div_eq_iff hs.ne']
    rw [show RS * H * Real.sqrt (kS t / (RS * H)) * Real.sqrt (kS t / (RS * H)) =
      RS * H * (Real.sqrt (kS t / (RS * H))) ^ 2 by ring, Real.sq_sqrt h1.le]
    field_simp
  rw [this]; ring

/-- ICL optimality: the unique minimizer and the minimal value. -/
lemma ICL_min (ht : IsFeasibleType t) (hRI : 0 < RI) {H : ℝ} (hH : 0 < H) (N : ℝ) (hN : 0 ≤ N) :
    PhiIf t RI H ≤ aI t / (N + cI t) + RI * N * H + eI t ∧
      (PhiIf t RI H = aI t / (N + cI t) + RI * N * H + eI t → N = NIf t RI H) := by
  have hk : 0 < RI * H := mul_pos hRI hH
  have hc := cI_pos ht
  have hA := aI_nonneg ht
  have hu := u0_pos ht H (RI := RI)
  have h1 : aI t ≤ RI * H * u0 t RI H ^ 2 := by
    have : Real.sqrt (aI t / (RI * H)) ≤ u0 t RI H := le_max_right _ _
    have h2 : aI t / (RI * H) ≤ u0 t RI H ^ 2 := by
      calc aI t / (RI * H) = Real.sqrt (aI t / (RI * H)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ u0 t RI H ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
    rw [div_le_iff₀ hk] at h2; linarith
  have h2 : cI t < u0 t RI H → RI * H * u0 t RI H ^ 2 = aI t := by
    intro hlt
    have : u0 t RI H = Real.sqrt (aI t / (RI * H)) := by
      unfold u0 at hlt ⊢; rcases max_cases (cI t) (Real.sqrt (aI t / (RI * H))) with h | h
      · rw [h.1] at hlt; exact absurd hlt (lt_irrefl _)
      · exact h.1
    rw [this, Real.sq_sqrt (by positivity)]; field_simp
  have := min_aux (aI t) (RI * H) (cI t) (u0 t RI H) hA hk hu (le_max_left _ _) h1 h2 (N + cI t)
    (by linarith) (by linarith)
  unfold PhiIf NIf
  constructor
  · have := this.1; nlinarith
  · intro he; have := this.2 (by nlinarith); linarith

lemma cost42_SFT_ge (ht : IsFeasibleType t) (hRS : 0 < RS) {H : ℝ} (hH : 0 < H) (N : ℝ≥0) :
    ((PhiSf t RS H : ℝ) : EReal) ≤ cost42 t RI RS .SFT H N := by
  rcases eq_zero_or_pos N with h0 | hN
  · rw [h0, cost42_SFT_zero ht]; exact le_top
  · rw [cost42_SFT_pos H N hN, EReal.coe_le_coe_iff]; exact (SFT_min ht hRS hH N hN).1

lemma cost42_SFT_opt (ht : IsFeasibleType t) (hRS : 0 < RS) {H : ℝ} (hH : 0 < H) :
    cost42 t RI RS .SFT H (Real.toNNReal (NSf t RS H)) = ((PhiSf t RS H : ℝ) : EReal) := by
  have hN := NSf_pos ht hRS hH
  rw [cost42_SFT_pos H _ (by simpa using hN), Real.coe_toNNReal _ hN.le]
  rfl

lemma Phi_SFT (ht : IsFeasibleType t) (hRS : 0 < RS) {H : ℝ} (hH : 0 < H) :
    Phi t RI RS .SFT H = ((PhiSf t RS H : ℝ) : EReal) :=
  le_antisymm ((iInf_le _ _).trans (cost42_SFT_opt ht hRS hH).le)
    (le_iInf fun N => cost42_SFT_ge ht hRS hH N)

lemma isOptN_SFT_iff (ht : IsFeasibleType t) (hRS : 0 < RS) {H : ℝ} (hH : 0 < H) (N : ℝ≥0) :
    IsOptN t RI RS .SFT H N ↔ (N : ℝ) = NSf t RS H := by
  constructor
  · intro hopt
    have h1 := hopt (Real.toNNReal (NSf t RS H))
    rw [cost42_SFT_opt ht hRS hH] at h1
    rcases eq_zero_or_pos N with h0 | hN
    · rw [h0, cost42_SFT_zero ht, top_le_iff] at h1; exact absurd h1 (EReal.coe_ne_top _)
    · rw [cost42_SFT_pos H N hN, EReal.coe_le_coe_iff] at h1
      exact (SFT_min ht hRS hH N hN).2 (le_antisymm (SFT_min ht hRS hH N hN).1 h1)
  · intro hN N'
    have hpos : 0 < N := by
      have := NSf_pos ht hRS hH; rw [← hN] at this; exact_mod_cast this
    rw [cost42_SFT_pos H N hpos, show kS t / (N : ℝ) + RS * N * H = PhiSf t RS H by
      unfold PhiSf; rw [hN]]
    exact cost42_SFT_ge ht hRS hH N'

lemma cost42_ICL_ge (ht : IsFeasibleType t) (hRI : 0 < RI) {H : ℝ} (hH : 0 < H) (N : ℝ≥0) :
    ((PhiIf t RI H : ℝ) : EReal) ≤ cost42 t RI RS .ICL H N := by
  rw [cost42_ICL, EReal.coe_le_coe_iff]; exact (ICL_min ht hRI hH N N.2).1

lemma cost42_ICL_opt (ht : IsFeasibleType t) (H : ℝ) :
    cost42 t RI RS .ICL H (Real.toNNReal (NIf t RI H)) = ((PhiIf t RI H : ℝ) : EReal) := by
  rw [cost42_ICL, Real.coe_toNNReal _ (NIf_nonneg H)]
  unfold PhiIf; congr 2; unfold NIf; ring

lemma Phi_ICL (ht : IsFeasibleType t) (hRI : 0 < RI) {H : ℝ} (hH : 0 < H) :
    Phi t RI RS .ICL H = ((PhiIf t RI H : ℝ) : EReal) :=
  le_antisymm ((iInf_le _ _).trans (cost42_ICL_opt ht H).le)
    (le_iInf fun N => cost42_ICL_ge ht hRI hH N)

lemma isOptN_ICL_iff (ht : IsFeasibleType t) (hRI : 0 < RI) {H : ℝ} (hH : 0 < H) (N : ℝ≥0) :
    IsOptN t RI RS .ICL H N ↔ (N : ℝ) = NIf t RI H := by
  constructor
  · intro hopt
    have h1 := hopt (Real.toNNReal (NIf t RI H))
    rw [cost42_ICL_opt ht H, cost42_ICL, EReal.coe_le_coe_iff] at h1
    exact (ICL_min ht hRI hH N N.2).2 (le_antisymm (ICL_min ht hRI hH N N.2).1 h1)
  · intro hN N'
    rw [show cost42 t RI RS .ICL H N = cost42 t RI RS .ICL H (Real.toNNReal (NIf t RI H)) by
      congr 1; rw [← hN, Real.toNNReal_coe], cost42_ICL_opt ht H]
    exact cost42_ICL_ge ht hRI hH N'

/-! ### Demands -/

/-- Part 1 in closed form: `R_ICL N_ICL(H) < R_SFT N_SFT(H)`. -/
lemma demand_lt (ht : IsFeasibleType t) (hRI : 0 < RI) (hRS : RI < RS) {H : ℝ} (hH : 0 < H) :
    RI * NIf t RI H < RS * NSf t RS H := by
  have hRS0 : 0 < RS := hRI.trans hRS
  have hN := NSf_pos ht hRS0 hH
  have hk := kS_pos ht
  have hA := aI_nonneg ht
  have hakS : aI t ≤ kS t := by
    unfold aI kS; have := ht.2.2.1; have := ht.2.2.2.2.1; nlinarith [sq_nonneg t.sigt]
  have hle : NIf t RI H ≤ Real.sqrt (aI t / (RI * H)) := by
    unfold NIf u0
    rcases max_cases (cI t) (Real.sqrt (aI t / (RI * H))) with h | h
    · rw [h.1]; simp
    · rw [h.1]; linarith [cI_pos ht]
  have h2 : (RI * Real.sqrt (aI t / (RI * H))) ^ 2 < (RS * NSf t RS H) ^ 2 := by
    unfold NSf
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [show RI ^ 2 * (aI t / (RI * H)) = RI * aI t / H by field_simp,
      show RS ^ 2 * (kS t / (RS * H)) = RS * kS t / H by field_simp]
    apply div_lt_div_of_pos_right _ hH
    calc RI * aI t ≤ RI * kS t := mul_le_mul_of_nonneg_left hakS hRI.le
      _ < RS * kS t := mul_lt_mul_of_pos_right hRS hk
  have h3 := lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
  calc RI * NIf t RI H ≤ RI * Real.sqrt (aI t / (RI * H)) := mul_le_mul_of_nonneg_left hle hRI.le
    _ < _ := h3

/-! ### Within-algorithm fixed points -/

/-- A fixed point `H = g(H)² + p` of an antitone, continuous, nonnegative `g` exists and is
unique. -/
lemma fixed_point_aux (g : ℝ → ℝ) (hc : ContinuousOn g (Ioi 0)) (ha : AntitoneOn g (Ioi 0))
    (hn : ∀ H, 0 < H → 0 ≤ g H) (p : ℝ) (hp : 0 < p) :
    ∃! H : ℝ, 0 < H ∧ H = g H ^ 2 + p := by
  set F : ℝ → ℝ := fun H => g H ^ 2 + p - H with hF
  have hanti : StrictAntiOn F (Ioi 0) := by
    intro x hx y hy hxy
    have := ha hx hy hxy.le
    have h1 : g y ^ 2 ≤ g x ^ 2 := pow_le_pow_left₀ (hn y hy) this 2
    simp only [hF]; linarith
  have hcF : ContinuousOn F (Icc p (p + g p ^ 2 + 1)) := by
    have : ContinuousOn g (Icc p (p + g p ^ 2 + 1)) :=
      hc.mono fun x hx => lt_of_lt_of_le hp hx.1
    exact ((this.pow 2).add continuousOn_const).sub continuousOn_id
  obtain ⟨H, hH, hFH⟩ : ∃ H ∈ Icc p (p + g p ^ 2 + 1), F H = 0 := by
    have hab : p ≤ p + g p ^ 2 + 1 := by nlinarith [sq_nonneg (g p)]
    have h0 : (0 : ℝ) ∈ Icc (F (p + g p ^ 2 + 1)) (F p) := by
      constructor
      · have hp' : (p : ℝ) ∈ Ioi 0 := hp
        have hq : p + g p ^ 2 + 1 ∈ Ioi (0 : ℝ) := by
          show 0 < p + g p ^ 2 + 1; nlinarith [sq_nonneg (g p)]
        have := ha hp' hq hab
        have h1 : g (p + g p ^ 2 + 1) ^ 2 ≤ g p ^ 2 := pow_le_pow_left₀ (hn _ hq) this 2
        simp only [hF]; linarith
      · simp only [hF]; nlinarith [sq_nonneg (g p)]
    exact intermediate_value_Icc' hab hcF h0
  refine ⟨H, ⟨lt_of_lt_of_le hp hH.1, by simp only [hF] at hFH; linarith⟩, ?_⟩
  rintro H' ⟨hH', he⟩
  by_contra hne
  have hpos : (0 : ℝ) < H := lt_of_lt_of_le hp hH.1
  have hF' : F H' = 0 := by simp only [hF]; linarith
  rcases lt_or_gt_of_ne hne with h | h
  · have := hanti hH' hpos h; linarith
  · have := hanti hpos hH' h; linarith

noncomputable def gS (H : ℝ) : ℝ := RS * NSf t RS H
noncomputable def gI (H : ℝ) : ℝ := RI * NIf t RI H

lemma gS_cont (hRS : 0 < RS) : ContinuousOn (gS (t := t) (RS := RS)) (Ioi 0) := by
  unfold gS NSf
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.sqrt
  apply ContinuousOn.div continuousOn_const (by fun_prop)
  intro x hx; exact (mul_pos hRS hx).ne'

lemma gS_anti (ht : IsFeasibleType t) (hRS : 0 < RS) : AntitoneOn (gS (t := t) (RS := RS)) (Ioi 0) := by
  intro x hx y hy hxy
  unfold gS NSf
  apply mul_le_mul_of_nonneg_left _ hRS.le
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_left (kS_pos ht).le (mul_pos hRS hx)
  exact mul_le_mul_of_nonneg_left hxy hRS.le

lemma gI_cont (hRI : 0 < RI) : ContinuousOn (gI (t := t) (RI := RI)) (Ioi 0) := by
  unfold gI NIf u0
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.sub _ continuousOn_const
  apply ContinuousOn.sup continuousOn_const
  apply ContinuousOn.sqrt
  apply ContinuousOn.div continuousOn_const (by fun_prop)
  intro x hx; exact (mul_pos hRI hx).ne'

lemma gI_anti (ht : IsFeasibleType t) (hRI : 0 < RI) : AntitoneOn (gI (t := t) (RI := RI)) (Ioi 0) := by
  intro x hx y hy hxy
  unfold gI NIf u0
  apply mul_le_mul_of_nonneg_left _ hRI.le
  apply sub_le_sub_right
  apply max_le_max le_rfl
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_left (aI_nonneg ht) (mul_pos hRI hx)
  exact mul_le_mul_of_nonneg_left hxy hRI.le

lemma fixedPt_SFT_iff (ht : IsFeasibleType t) (hRS : 0 < RS) (p : ℝ) (hp : 0 < p) (H : ℝ) :
    IsWithinFixedPt t RI RS p .SFT H ↔ 0 < H ∧ H = gS (t := t) (RS := RS) H ^ 2 + p := by
  constructor
  · rintro ⟨N, hN, hH⟩
    have hpos : 0 < H := by rw [hH]; positivity
    refine ⟨hpos, ?_⟩
    rw [(isOptN_SFT_iff ht hRS hpos N).1 hN] at hH
    simpa [gS, rates] using hH
  · rintro ⟨hpos, hH⟩
    refine ⟨Real.toNNReal (NSf t RS H), (isOptN_SFT_iff ht hRS hpos _).2
      (Real.coe_toNNReal _ (NSf_pos ht hRS hpos).le), ?_⟩
    rw [Real.coe_toNNReal _ (NSf_pos ht hRS hpos).le]; simpa [gS, rates] using hH

lemma fixedPt_ICL_iff (ht : IsFeasibleType t) (hRI : 0 < RI) (p : ℝ) (hp : 0 < p) (H : ℝ) :
    IsWithinFixedPt t RI RS p .ICL H ↔ 0 < H ∧ H = gI (t := t) (RI := RI) H ^ 2 + p := by
  constructor
  · rintro ⟨N, hN, hH⟩
    have hpos : 0 < H := by rw [hH]; positivity
    refine ⟨hpos, ?_⟩
    rw [(isOptN_ICL_iff ht hRI hpos N).1 hN] at hH
    simpa [gI, rates] using hH
  · rintro ⟨hpos, hH⟩
    refine ⟨Real.toNNReal (NIf t RI H), (isOptN_ICL_iff ht hRI hpos _).2
      (Real.coe_toNNReal _ (NIf_nonneg H)), ?_⟩
    rw [Real.coe_toNNReal _ (NIf_nonneg H)]; simpa [gI, rates] using hH

/-! ### The separator `ψ` -/

noncomputable def psiR (H : ℝ) : ℝ := PhiSf t RS H - PhiIf t RI H

lemma psi_eq (ht : IsFeasibleType t) (hRI : 0 < RI) (hRS : 0 < RS) {H : ℝ} (hH : 0 < H) :
    psi t RI RS H = ((psiR (t := t) (RI := RI) (RS := RS) H : ℝ) : EReal) := by
  unfold psi psiR
  rw [Phi_SFT ht hRS hH, Phi_ICL ht hRI hH, ← EReal.coe_sub]

lemma PhiIf_ge (ht : IsFeasibleType t) (hRI : 0 < RI) {H : ℝ} (hH : 0 < H) : eI t ≤ PhiIf t RI H := by
  unfold PhiIf
  have := u0_pos ht H (RI := RI)
  have := aI_nonneg ht
  have := NIf_nonneg H (t := t) (RI := RI)
  have : 0 ≤ aI t / u0 t RI H := by positivity
  have : 0 ≤ RI * NIf t RI H * H := by positivity
  linarith

lemma PhiIf_le (ht : IsFeasibleType t) (hRI : 0 < RI) {H : ℝ} (hH : 0 < H) :
    PhiIf t RI H ≤ aI t / cI t + eI t := by
  have := (ICL_min ht hRI hH 0 le_rfl).1
  simpa using this

lemma PhiIf_of_ge (ht : IsFeasibleType t) (hRI : 0 < RI) {H : ℝ} (hH : 0 < H)
    (h : aI t / (RI * cI t ^ 2) ≤ H) : PhiIf t RI H = aI t / cI t + eI t := by
  have hc := cI_pos ht
  have hu : u0 t RI H = cI t := by
    unfold u0; apply max_eq_left
    rw [Real.sqrt_le_left hc.le]
    rw [div_le_iff₀ (mul_pos hRI hH)]
    rw [div_le_iff₀ (by positivity)] at h; nlinarith
  unfold PhiIf NIf; rw [hu]; simp

lemma PhiIf_of_le (ht : IsFeasibleType t) (hRI : 0 < RI) {H : ℝ} (hH : 0 < H)
    (h : H ≤ aI t / (RI * cI t ^ 2)) :
    PhiIf t RI H = 2 * Real.sqrt (aI t * RI) * Real.sqrt H - RI * cI t * H + eI t := by
  have hc := cI_pos ht
  have hA := aI_nonneg ht
  have hapos : 0 < aI t := by
    by_contra hn; push_neg at hn
    have : aI t = 0 := le_antisymm hn hA
    rw [this, zero_div] at h; linarith
  have hu : u0 t RI H = Real.sqrt (aI t / (RI * H)) := by
    unfold u0; apply max_eq_right
    rw [Real.le_sqrt hc.le (by positivity), le_div_iff₀ (mul_pos hRI hH)]
    rw [le_div_iff₀ (by positivity)] at h; nlinarith
  unfold PhiIf NIf; rw [hu]
  have hs : 0 < Real.sqrt (aI t / (RI * H)) := Real.sqrt_pos.mpr (by positivity)
  have e1 : Real.sqrt (aI t / (RI * H)) * (RI * H) = Real.sqrt (aI t * RI) * Real.sqrt H := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show aI t * RI * H = (RI * H) ^ 2 * (aI t / (RI * H)) by field_simp]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  have e2 : aI t / Real.sqrt (aI t / (RI * H)) = Real.sqrt (aI t * RI) * Real.sqrt H := by
    rw [div_eq_iff hs.ne', ← e1]
    rw [show Real.sqrt (aI t / (RI * H)) * (RI * H) * Real.sqrt (aI t / (RI * H)) =
      Real.sqrt (aI t / (RI * H)) ^ 2 * (RI * H) by ring, Real.sq_sqrt (by positivity)]
    field_simp
  rw [e2]
  nlinarith [e1]

lemma psiR_strictMono (ht : IsFeasibleType t) (hRI : 0 < RI) (hRS : RI < RS) :
    StrictMonoOn (psiR (t := t) (RI := RI) (RS := RS)) (Ioi 0) := by
  have hRS0 : 0 < RS := hRI.trans hRS
  have hc := cI_pos ht
  have hk := kS_pos ht
  have hA := aI_nonneg ht
  set H0 := aI t / (RI * cI t ^ 2) with hH0
  have hH0n : 0 ≤ H0 := by positivity
  have hsq : Real.sqrt (aI t * RI) < Real.sqrt (kS t * RS) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    have hakS : aI t ≤ kS t := by
      unfold aI kS; have := ht.2.2.1; have := ht.2.2.2.2.1; nlinarith [sq_nonneg t.sigt]
    calc aI t * RI ≤ kS t * RI := mul_le_mul_of_nonneg_right hakS hRI.le
      _ < kS t * RS := mul_lt_mul_of_pos_left hRS hk
  have hPS : ∀ H, 0 < H → PhiSf t RS H = 2 * Real.sqrt (kS t * RS) * Real.sqrt H := by
    intro H hH; rw [PhiSf_eq ht hRS0 hH, Real.sqrt_mul (by positivity)]; ring
  -- formula on each region
  have fA : ∀ H, 0 < H → H ≤ H0 → psiR (t := t) (RI := RI) (RS := RS) H =
      2 * (Real.sqrt (kS t * RS) - Real.sqrt (aI t * RI)) * Real.sqrt H + RI * cI t * H - eI t := by
    intro H hH h; unfold psiR; rw [hPS H hH, PhiIf_of_le ht hRI hH h]; ring
  have fB : ∀ H, 0 < H → H0 ≤ H → psiR (t := t) (RI := RI) (RS := RS) H =
      2 * Real.sqrt (kS t * RS) * Real.sqrt H - (aI t / cI t + eI t) := by
    intro H hH h; unfold psiR; rw [hPS H hH, PhiIf_of_ge ht hRI hH h]
  have mA : ∀ x y, 0 < x → x < y → y ≤ H0 → psiR (t := t) (RI := RI) (RS := RS) x <
      psiR (t := t) (RI := RI) (RS := RS) y := by
    intro x y hx hxy hy
    rw [fA x hx (hxy.le.trans hy), fA y (hx.trans hxy) hy]
    have := Real.sqrt_lt_sqrt hx.le hxy
    have : 0 < Real.sqrt (kS t * RS) - Real.sqrt (aI t * RI) := by linarith
    nlinarith [mul_lt_mul_of_pos_left hxy (mul_pos hRI hc)]
  have mB : ∀ x y, 0 < x → x < y → H0 ≤ x → psiR (t := t) (RI := RI) (RS := RS) x <
      psiR (t := t) (RI := RI) (RS := RS) y := by
    intro x y hx hxy hx0
    rw [fB x hx hx0, fB y (hx.trans hxy) (hx0.trans hxy.le)]
    have := Real.sqrt_lt_sqrt hx.le hxy
    have : 0 < Real.sqrt (kS t * RS) := lt_of_le_of_lt (Real.sqrt_nonneg _) hsq
    nlinarith
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  rcases le_or_gt y H0 with hyH | hyH
  · exact mA x y hx' hxy hyH
  rcases le_or_gt H0 x with hxH | hxH
  · exact mB x y hx' hxy hxH
  · -- x < H0 < y
    have hH0p : 0 < H0 := hx'.trans hxH
    calc psiR (t := t) (RI := RI) (RS := RS) x < psiR (t := t) (RI := RI) (RS := RS) H0 :=
          mA x H0 hx' hxH le_rfl
      _ < _ := mB H0 y hH0p hyH le_rfl

lemma psiR_cont (ht : IsFeasibleType t) (hRI : 0 < RI) (hRS : 0 < RS) :
    ContinuousOn (psiR (t := t) (RI := RI) (RS := RS)) (Ioi 0) := by
  have hc := cI_pos ht
  unfold psiR PhiSf PhiIf NIf
  apply ContinuousOn.sub
  · apply ContinuousOn.add
    · apply ContinuousOn.div continuousOn_const
      · unfold NSf; apply ContinuousOn.sqrt; apply ContinuousOn.div continuousOn_const (by fun_prop)
        intro x hx; exact (mul_pos hRS hx).ne'
      · intro x hx; exact (NSf_pos ht hRS hx).ne'
    · apply ContinuousOn.mul _ continuousOn_id
      apply ContinuousOn.mul continuousOn_const
      unfold NSf; apply ContinuousOn.sqrt; apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx; exact (mul_pos hRS hx).ne'
  · have hu : ContinuousOn (u0 t RI) (Ioi 0) := by
      unfold u0; apply ContinuousOn.sup continuousOn_const
      apply ContinuousOn.sqrt; apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx; exact (mul_pos hRI hx).ne'
    apply ContinuousOn.add _ continuousOn_const
    apply ContinuousOn.add
    · apply ContinuousOn.div continuousOn_const hu
      intro x _; exact (u0_pos ht x).ne'
    · apply ContinuousOn.mul _ continuousOn_id
      exact ContinuousOn.mul continuousOn_const (hu.sub continuousOn_const)

lemma psiR_root (ht : IsFeasibleType t) (hRI : 0 < RI) (hRS : RI < RS) (hrd : t.r < t.d) :
    ∃! H : ℝ, 0 < H ∧ psiR (t := t) (RI := RI) (RS := RS) H = 0 := by
  have hRS0 : 0 < RS := hRI.trans hRS
  have hk := kS_pos ht
  have hc := cI_pos ht
  have hA := aI_nonneg ht
  have he : 0 < eI t := by unfold eI; have := ht.2.2.2.2.2.2.2; have : 0 < t.d - t.r := by linarith
                           positivity
  set Hlo := eI t ^ 2 / (16 * (kS t * RS)) with hHlo
  set Hhi := ((aI t / cI t + eI t) ^ 2 + 1) / (4 * (kS t * RS)) with hHhi
  have hlo : 0 < Hlo := by positivity
  have hlohi : Hlo ≤ Hhi := by
    rw [hHlo, hHhi, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ aI t / cI t := by positivity
    have h1 : eI t ^ 2 ≤ (aI t / cI t + eI t) ^ 2 := by nlinarith
    have hK : 0 < kS t * RS := mul_pos hk hRS0
    nlinarith [mul_le_mul_of_nonneg_right h1 hK.le]
  have vlo : psiR (t := t) (RI := RI) (RS := RS) Hlo < 0 := by
    have h1 := PhiIf_ge ht hRI hlo (t := t)
    unfold psiR; rw [PhiSf_eq ht hRS0 hlo]
    have : Real.sqrt (kS t * RS * Hlo) = eI t / 4 := by
      rw [show kS t * RS * Hlo = (eI t / 4) ^ 2 by rw [hHlo]; field_simp; ring]
      exact Real.sqrt_sq (by positivity)
    rw [this]; linarith
  have vhi : 0 < psiR (t := t) (RI := RI) (RS := RS) Hhi := by
    have hhi : 0 < Hhi := hlo.trans_le hlohi
    have h1 := PhiIf_le ht hRI hhi (t := t)
    unfold psiR; rw [PhiSf_eq ht hRS0 hhi]
    have : Real.sqrt (kS t * RS * Hhi) = Real.sqrt ((aI t / cI t + eI t) ^ 2 + 1) / 2 := by
      rw [show kS t * RS * Hhi = ((aI t / cI t + eI t) ^ 2 + 1) / 2 ^ 2 by rw [hHhi]; field_simp; ring]
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
    rw [this]
    have : aI t / cI t + eI t < Real.sqrt ((aI t / cI t + eI t) ^ 2 + 1) := by
      rw [Real.lt_sqrt (by positivity)]; linarith
    linarith
  have hcont : ContinuousOn (psiR (t := t) (RI := RI) (RS := RS)) (Icc Hlo Hhi) :=
    (psiR_cont ht hRI hRS0).mono fun x hx => lt_of_lt_of_le hlo hx.1
  obtain ⟨H, hH, hH0⟩ := intermediate_value_Icc hlohi hcont ⟨vlo.le, vhi.le⟩
  refine ⟨H, ⟨lt_of_lt_of_le hlo hH.1, hH0⟩, ?_⟩
  rintro H' ⟨hH', h0⟩
  have hHp : 0 < H := lt_of_lt_of_le hlo hH.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := psiR_strictMono ht hRI hRS hH' hHp h; linarith
  · have := psiR_strictMono ht hRI hRS hHp hH' h; linarith

/-! ### Best responses and equilibria of the homogeneous game -/

lemma hom_cost (p : ℝ) (x : Action) (R : ℝ≥0) :
    (homGame t RI RS p).cost () x R = cost42 t RI RS x.1 (p + (R : ℝ) ^ 2) x.2 := rfl

lemma err42_ne_bot (a : Alg) (N : ℝ≥0) : err42 t a N ≠ ⊥ := by
  cases a with
  | ICL => exact EReal.coe_ne_bot _
  | SFT =>
    simp only [err42]
    split_ifs
    · exact top_ne_bot
    · exact EReal.zero_ne_bot
    · exact EReal.coe_ne_bot _

/-- Revealed preference in the homogeneous game. -/
lemma hom_demand_anti (p : ℝ) (R₁ R₂ : ℝ≥0) (hR : R₁ < R₂) (x y : Action)
    (hx : x ∈ (homGame t RI RS p).BR () R₁) (hy : y ∈ (homGame t RI RS p).BR () R₂) :
    rates RI RS y.1 * (y.2 : ℝ) ≤ rates RI RS x.1 * (x.2 : ℝ) := by
  have hH : p + (R₁ : ℝ) ^ 2 < p + (R₂ : ℝ) ^ 2 := by
    have : (R₁ : ℝ) < R₂ := hR
    have : (R₁ : ℝ) ^ 2 < (R₂ : ℝ) ^ 2 := pow_lt_pow_left₀ this R₁.2 two_ne_zero
    linarith
  have h1 := hx.2 y trivial
  have h2 := hy.2 x trivial
  have h3 := hx.2 (Alg.ICL, 0) trivial
  have h4 := hy.2 (Alg.ICL, 0) trivial
  simp only [hom_cost, cost42] at h1 h2 h3 h4
  have fin : ∀ z : Action, ∀ q H : ℝ, err42 t z.1 z.2 + (q : EReal) ≤
      err42 t Alg.ICL 0 + (((rates RI RS Alg.ICL * ((0 : ℝ≥0) : ℝ) * H) : ℝ) : EReal) →
      ∃ e : ℝ, err42 t z.1 z.2 = (e : EReal) := by
    intro z q H hz
    have hb := err42_ne_bot (t := t) z.1 z.2
    have htop : err42 t z.1 z.2 ≠ ⊤ := by
      intro he
      rw [he, EReal.top_add_coe] at hz
      simp only [err42, ← EReal.coe_add, top_le_iff] at hz
      exact EReal.coe_ne_top _ hz
    exact ⟨_, (EReal.coe_toReal htop hb).symm⟩
  obtain ⟨ex, hex⟩ := fin x _ _ h3
  obtain ⟨ey, hey⟩ := fin y _ _ h4
  rw [hex, hey, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
  nlinarith

lemma hom_cong_anti (p : ℝ) (R₁ R₂ : ℝ≥0) (hR : R₁ < R₂) (π₁ π₂ : Kernel Unit Action)
    (h₁ : (homGame t RI RS p).IsEquilibrium π₁ R₁) (h₂ : (homGame t RI RS p).IsEquilibrium π₂ R₂) :
    R₂ ≤ R₁ := by
  obtain ⟨hk₁, hb₁, hc₁⟩ := h₁
  obtain ⟨hk₂, hb₂, hc₂⟩ := h₂
  have key : ∀ᵐ u ∂(homGame t RI RS p).typeDist,
      ∫⁻ x, ENNReal.ofReal ((homGame t RI RS p).rate x.1 * (x.2 : ℝ)) ∂(π₂ u) ≤
      ∫⁻ x, ENNReal.ofReal ((homGame t RI RS p).rate x.1 * (x.2 : ℝ)) ∂(π₁ u) := by
    filter_upwards [hb₁, hb₂] with u ht₁ ht₂
    set c : ℝ≥0∞ := ⨅ x ∈ (homGame t RI RS p).BR u R₁,
      ENNReal.ofReal ((homGame t RI RS p).rate x.1 * (x.2 : ℝ)) with hc
    calc ∫⁻ x, ENNReal.ofReal ((homGame t RI RS p).rate x.1 * (x.2 : ℝ)) ∂(π₂ u)
        ≤ ∫⁻ _x, c ∂(π₂ u) := by
          apply lintegral_mono_ae
          filter_upwards [ht₂] with y hy
          apply le_iInf₂
          intro x hx
          exact ENNReal.ofReal_le_ofReal (hom_demand_anti p R₁ R₂ hR x y hx hy)
      _ = c := by simp
      _ = ∫⁻ _x, c ∂(π₁ u) := by simp
      _ ≤ _ := by
          apply lintegral_mono_ae
          filter_upwards [ht₁] with x hx
          exact iInf₂_le x hx
  have : (homGame t RI RS p).congestion π₂ ≤ (homGame t RI RS p).congestion π₁ :=
    lintegral_mono_ae key
  rw [hc₁, hc₂] at this
  exact_mod_cast this

lemma hom_cong_unique (p : ℝ) (R₁ R₂ : ℝ≥0) (π₁ π₂ : Kernel Unit Action)
    (h₁ : (homGame t RI RS p).IsEquilibrium π₁ R₁) (h₂ : (homGame t RI RS p).IsEquilibrium π₂ R₂) :
    R₁ = R₂ := by
  rcases lt_trichotomy R₁ R₂ with h | h | h
  · exact absurd (hom_cong_anti p R₁ R₂ h π₁ π₂ h₁ h₂) (not_le.mpr h)
  · exact h
  · exact absurd (hom_cong_anti p R₂ R₁ h π₂ π₁ h₂ h₁) (not_le.mpr h)

/-- Best responses at per-unit cost `H = p + R² > 0`. -/
lemma hom_BR_iff (ht : IsFeasibleType t) (hRI : 0 < RI) (hRS : 0 < RS) (p : ℝ) (R : ℝ≥0)
    (hH : 0 < p + (R : ℝ) ^ 2) (x : Action) :
    x ∈ (homGame t RI RS p).BR () R ↔
      (x.1 = .SFT ∧ (x.2 : ℝ) = NSf t RS (p + (R : ℝ) ^ 2) ∧
        PhiSf t RS (p + (R : ℝ) ^ 2) ≤ PhiIf t RI (p + (R : ℝ) ^ 2)) ∨
      (x.1 = .ICL ∧ (x.2 : ℝ) = NIf t RI (p + (R : ℝ) ^ 2) ∧
        PhiIf t RI (p + (R : ℝ) ^ 2) ≤ PhiSf t RS (p + (R : ℝ) ^ 2)) := by
  set H := p + (R : ℝ) ^ 2 with hHdef
  obtain ⟨a, N⟩ := x
  constructor
  · rintro ⟨-, hx⟩
    simp only [hom_cost] at hx
    cases a with
    | SFT =>
      have hopt : IsOptN t RI RS .SFT H N := fun N' => hx (.SFT, N') trivial
      have hN := (isOptN_SFT_iff ht hRS hH N).1 hopt
      have hc : cost42 t RI RS .SFT H N = ((PhiSf t RS H : ℝ) : EReal) := by
        rw [show N = Real.toNNReal (NSf t RS H) by rw [← hN, Real.toNNReal_coe]]
        exact cost42_SFT_opt ht hRS hH
      have := hx (.ICL, Real.toNNReal (NIf t RI H)) trivial
      simp only at this
      rw [hc, cost42_ICL_opt ht H, EReal.coe_le_coe_iff] at this
      exact Or.inl ⟨rfl, hN, this⟩
    | ICL =>
      have hopt : IsOptN t RI RS .ICL H N := fun N' => hx (.ICL, N') trivial
      have hN := (isOptN_ICL_iff ht hRI hH N).1 hopt
      have hc : cost42 t RI RS .ICL H N = ((PhiIf t RI H : ℝ) : EReal) := by
        rw [show N = Real.toNNReal (NIf t RI H) by rw [← hN, Real.toNNReal_coe]]
        exact cost42_ICL_opt ht H
      have := hx (.SFT, Real.toNNReal (NSf t RS H)) trivial
      simp only at this
      rw [hc, cost42_SFT_opt ht hRS hH, EReal.coe_le_coe_iff] at this
      exact Or.inr ⟨rfl, hN, this⟩
  · intro h
    refine ⟨trivial, ?_⟩
    rintro ⟨b, N'⟩ -
    simp only [hom_cost]
    have hy : ∀ b : Alg, ((min (PhiSf t RS H) (PhiIf t RI H) : ℝ) : EReal) ≤ cost42 t RI RS b H N' := by
      intro b
      cases b with
      | SFT => exact (EReal.coe_le_coe_iff.2 (min_le_left _ _)).trans (cost42_SFT_ge ht hRS hH N')
      | ICL => exact (EReal.coe_le_coe_iff.2 (min_le_right _ _)).trans (cost42_ICL_ge ht hRI hH N')
    rcases h with ⟨ha, hN, hle⟩ | ⟨ha, hN, hle⟩
    · simp only at ha hN; subst ha
      rw [show N = Real.toNNReal (NSf t RS H) by rw [← hN, Real.toNNReal_coe],
        cost42_SFT_opt ht hRS hH]
      refine le_trans ?_ (hy b)
      rw [min_eq_left hle]
    · simp only at ha hN; subst ha
      rw [show N = Real.toNNReal (NIf t RI H) by rw [← hN, Real.toNNReal_coe],
        cost42_ICL_opt ht H]
      refine le_trans ?_ (hy b)
      rw [min_eq_right hle]

/-- The lintegral over a measure concentrated on two distinct points. -/
lemma lintegral_two_points (ν : Measure Action) (xS xI : Action) (hne : xS ≠ xI)
    (hν : ∀ᵐ x ∂ν, x = xS ∨ x = xI) (f : Action → ℝ≥0∞) :
    ∫⁻ x, f x ∂ν = f xS * ν {xS} + f xI * ν {xI} := by
  have hsub : ∀ᵐ x ∂ν, x ∈ ({xS} ∪ {xI} : Set Action) := by
    filter_upwards [hν] with x hx; rcases hx with h | h <;> simp [h]
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hsub]
  rw [lintegral_union (measurableSet_singleton _)
    (Set.disjoint_singleton.2 hne), lintegral_singleton, lintegral_singleton]

lemma mass_two_points (ν : Measure Action) [IsProbabilityMeasure ν] (xS xI : Action) (hne : xS ≠ xI)
    (hν : ∀ᵐ x ∂ν, x = xS ∨ x = xI) : ν {xS} + ν {xI} = 1 := by
  have := lintegral_two_points ν xS xI hne hν (fun _ => 1)
  simp only [lintegral_const, measure_univ, one_mul] at this
  exact this.symm

/-- Part 4 of Theorem 4.3. -/
lemma part4 (ht : IsFeasibleType t) (hRI : 0 < RI) (hRS : RI < RS) (p : ℝ) (hp : 0 < p)
    (HS HI Hsep : ℝ) (hS : 0 < HS ∧ HS = gS (t := t) (RS := RS) HS ^ 2 + p)
    (hI : 0 < HI ∧ HI = gI (t := t) (RI := RI) HI ^ 2 + p)
    (hsep : 0 < Hsep ∧ psiR (t := t) (RI := RI) (RS := RS) Hsep = 0) (hIS : HI < HS) :
    ∃ NS NI : ℝ≥0, IsOptN t RI RS .SFT (max HI (min Hsep HS)) NS ∧
        IsOptN t RI RS .ICL (max HI (min Hsep HS)) NI ∧
        (∃ (π : Kernel Unit Action) (R : ℝ≥0), (homGame t RI RS p).IsEquilibrium π R ∧
          (R : ℝ) = Real.sqrt (max HI (min Hsep HS) - p) ∧
          π () {(Alg.SFT, NS)} = ENNReal.ofReal
            ((Real.sqrt (max HI (min Hsep HS) - p) - RI * NI) / (RS * NS - RI * NI)) ∧
          π () {(Alg.ICL, NI)} = ENNReal.ofReal (1 -
            (Real.sqrt (max HI (min Hsep HS) - p) - RI * NI) / (RS * NS - RI * NI))) ∧
        ∀ (π : Kernel Unit Action) (R : ℝ≥0), (homGame t RI RS p).IsEquilibrium π R →
          (R : ℝ) = Real.sqrt (max HI (min Hsep HS) - p) ∧
          π () {(Alg.SFT, NS)} = ENNReal.ofReal
            ((Real.sqrt (max HI (min Hsep HS) - p) - RI * NI) / (RS * NS - RI * NI)) ∧
          π () {(Alg.ICL, NI)} = ENNReal.ofReal (1 -
            (Real.sqrt (max HI (min Hsep HS) - p) - RI * NI) / (RS * NS - RI * NI)) := by
  have hRS0 : 0 < RS := hRI.trans hRS
  set Hs := max HI (min Hsep HS) with hHs
  have hHI_le : HI ≤ Hs := le_max_left _ _
  have hHs_le : Hs ≤ HS := max_le hIS.le (min_le_right _ _)
  have hIp : p ≤ HI := by rw [hI.2]; nlinarith [sq_nonneg (gI (t := t) (RI := RI) HI)]
  have hHs_pos : 0 < Hs := lt_of_lt_of_le hI.1 hHI_le
  have hHI_mem : HI ∈ Ioi (0 : ℝ) := hI.1
  have hHs_mem : Hs ∈ Ioi (0 : ℝ) := hHs_pos
  have hHS_mem : HS ∈ Ioi (0 : ℝ) := hS.1
  have hHsep_mem : Hsep ∈ Ioi (0 : ℝ) := hsep.1
  set gs := gS (t := t) (RS := RS) Hs with hgs
  set gi := gI (t := t) (RI := RI) Hs with hgi
  have hgi0 : 0 ≤ gi := mul_nonneg hRI.le (NIf_nonneg Hs)
  have hgs0 : 0 ≤ gs := mul_nonneg hRS0.le (NSf_pos ht hRS0 hHs_pos).le
  have hlt : gi < gs := demand_lt ht hRI hRS hHs_pos
  set Rs := Real.sqrt (Hs - p) with hRs
  have hRs0 : 0 ≤ Rs := Real.sqrt_nonneg _
  have hRs2 : Rs ^ 2 = Hs - p := Real.sq_sqrt (by linarith)
  have hgiR : gi ≤ Rs := by
    have h1 : gi ≤ gI (t := t) (RI := RI) HI := gI_anti ht hRI hHI_mem hHs_mem hHI_le
    have h2 : gi ^ 2 ≤ Hs - p := by
      have := pow_le_pow_left₀ hgi0 h1 2; linarith [hI.2]
    rw [hRs]; exact Real.le_sqrt_of_sq_le h2
  have hRgs : Rs ≤ gs := by
    have h1 : gS (t := t) (RS := RS) HS ≤ gs := gS_anti ht hRS0 hHs_mem hHS_mem hHs_le
    have h0 : 0 ≤ gS (t := t) (RS := RS) HS := mul_nonneg hRS0.le (NSf_pos ht hRS0 hS.1).le
    have h2 : Hs - p ≤ gs ^ 2 := by
      have := pow_le_pow_left₀ h0 h1 2; linarith [hS.2]
    rw [hRs]; exact Real.sqrt_le_iff.2 ⟨hgs0, h2⟩ |>.trans_eq' rfl
  set lam := (Rs - gi) / (gs - gi) with hlam
  have hden : 0 < gs - gi := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
  have hlam1 : lam ≤ 1 := by rw [hlam, div_le_one hden]; linarith
  have hcomb : lam * gs + (1 - lam) * gi = Rs := by
    rw [hlam]; field_simp; ring
  -- which actions are best responses at `Rs`
  have hHeq : p + Rs ^ 2 = Hs := by rw [hRs2]; ring
  have hmono := (psiR_strictMono ht hRI hRS (t := t))
  have bS : 0 < lam → PhiSf t RS Hs ≤ PhiIf t RI Hs := by
    intro hl
    have hne : Hs ≠ HI := by
      intro he
      have : Rs = gi := by
        have h1 : Hs - p = gi ^ 2 := by rw [hgi, he]; linarith [hI.2]
        rw [hRs, h1, Real.sqrt_sq hgi0]
      rw [hlam, this, sub_self, zero_div] at hl; exact lt_irrefl _ hl
    have h1 : Hs ≤ Hsep := by
      have : HI < Hs := lt_of_le_of_ne hHI_le (Ne.symm hne)
      rw [hHs] at this ⊢
      rcases max_cases HI (min Hsep HS) with h | h
      · rw [h.1] at this; exact absurd this (lt_irrefl _)
      · rw [h.1]; exact min_le_left _ _
    have := (hmono.le_iff_le hHs_mem hHsep_mem).2 h1
    rw [hsep.2] at this; unfold psiR at this; linarith
  have bI : lam < 1 → PhiIf t RI Hs ≤ PhiSf t RS Hs := by
    intro hl
    have hne : Hs ≠ HS := by
      intro he
      have : Rs = gs := by
        have h1 : Hs - p = gs ^ 2 := by rw [hgs, he]; linarith [hS.2]
        rw [hRs, h1, Real.sqrt_sq hgs0]
      rw [hlam, this, div_self hden.ne'] at hl; exact lt_irrefl _ hl
    have h1 : Hsep ≤ Hs := by
      have h2 : Hs < HS := lt_of_le_of_ne hHs_le hne
      rcases min_cases Hsep HS with h | h
      · rw [hHs, h.1]; exact le_max_right _ _
      · exfalso; rw [hHs, h.1, max_eq_right hIS.le] at h2; exact lt_irrefl _ h2
    have := (hmono.le_iff_le hHsep_mem hHs_mem).2 h1
    rw [hsep.2] at this; unfold psiR at this; linarith
  -- the actions
  set NS := Real.toNNReal (NSf t RS Hs) with hNS
  set NI := Real.toNNReal (NIf t RI Hs) with hNI
  have hNSr : (NS : ℝ) = NSf t RS Hs := Real.coe_toNNReal _ (NSf_pos ht hRS0 hHs_pos).le
  have hNIr : (NI : ℝ) = NIf t RI Hs := Real.coe_toNNReal _ (NIf_nonneg Hs)
  have hgsN : RS * (NS : ℝ) = gs := by rw [hNSr]; rfl
  have hgiN : RI * (NI : ℝ) = gi := by rw [hNIr]; rfl
  set xS : Action := (Alg.SFT, NS)
  set xI : Action := (Alg.ICL, NI)
  have hne : xS ≠ xI := by intro h; simp [xS, xI] at h
  set R : ℝ≥0 := Real.toNNReal Rs with hR
  have hRr : (R : ℝ) = Rs := Real.coe_toNNReal _ hRs0
  have hHR : p + (R : ℝ) ^ 2 = Hs := by rw [hRr, hHeq]
  have hHRpos : 0 < p + (R : ℝ) ^ 2 := by rw [hHR]; exact hHs_pos
  have memS : 0 < lam → xS ∈ (homGame t RI RS p).BR () R := by
    intro hl
    rw [hom_BR_iff ht hRI hRS0 p R hHRpos, hHR]
    exact Or.inl ⟨rfl, hNSr, bS hl⟩
  have memI : lam < 1 → xI ∈ (homGame t RI RS p).BR () R := by
    intro hl
    rw [hom_BR_iff ht hRI hRS0 p R hHRpos, hHR]
    exact Or.inr ⟨rfl, hNIr, bI hl⟩
  have hBRsub : ∀ R' : ℝ≥0, R' = R → ∀ x ∈ (homGame t RI RS p).BR () R', x = xS ∨ x = xI := by
    intro R' hR' x hx
    rw [hR'] at hx
    rw [hom_BR_iff ht hRI hRS0 p R hHRpos, hHR] at hx
    obtain ⟨a, N⟩ := x
    rcases hx with ⟨ha, hN, -⟩ | ⟨ha, hN, -⟩
    · left; simp only at ha hN; subst ha
      simp only [xS, Prod.mk.injEq, true_and]
      rw [hNS, ← hN, Real.toNNReal_coe]
    · right; simp only at ha hN; subst ha
      simp only [xI, Prod.mk.injEq, true_and]
      rw [hNI, ← hN, Real.toNNReal_coe]
  -- rewrite the target probabilities
  have hlamE : (Real.sqrt (Hs - p) - RI * NI) / (RS * NS - RI * NI) = lam := by
    rw [hgsN, hgiN]
  have hconstr : ∃ π : Kernel Unit Action, (homGame t RI RS p).IsEquilibrium π R ∧
      π () {(Alg.SFT, NS)} = ENNReal.ofReal lam ∧ π () {(Alg.ICL, NI)} = ENNReal.ofReal (1 - lam) := by
    set μ : Measure Action := ENNReal.ofReal lam • Measure.dirac xS +
      ENNReal.ofReal (1 - lam) • Measure.dirac xI with hμ
    have hμprob : IsProbabilityMeasure μ := by
      constructor
      simp only [hμ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add hlam0 (by linarith)]; simp
    have hSI : (Alg.ICL, NI) ∉ ({(Alg.SFT, NS)} : Set Action) := by simp
    have hIS' : (Alg.SFT, NS) ∉ ({(Alg.ICL, NI)} : Set Action) := by simp
    refine ⟨Kernel.const Unit μ, ⟨⟨fun _ => hμprob⟩, ?_, ?_⟩, ?_, ?_⟩
    · apply Filter.Eventually.of_forall
      intro u
      simp only [Kernel.const_apply]
      rw [ae_iff]
      simp only [hμ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
      have e1 : ENNReal.ofReal lam * ({x | x ∉ (homGame t RI RS p).BR () R}.indicator 1 xS) = 0 := by
        rcases hlam0.lt_or_eq with hl | hl
        · rw [Set.indicator_of_notMem (by simpa using memS hl), mul_zero]
        · rw [← hl, ENNReal.ofReal_zero, zero_mul]
      have e2 : ENNReal.ofReal (1 - lam) *
          ({x | x ∉ (homGame t RI RS p).BR () R}.indicator 1 xI) = 0 := by
        rcases hlam1.lt_or_eq with hl | hl
        · rw [Set.indicator_of_notMem (by simpa using memI hl), mul_zero]
        · rw [hl, sub_self, ENNReal.ofReal_zero, zero_mul]
      rw [e1, e2, add_zero]
    · simp only [LSCG.congestion, homGame, Kernel.const_apply]
      rw [lintegral_dirac]
      rw [hμ, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac, lintegral_dirac]
      simp only [xS, xI, rates, smul_eq_mul]
      rw [hgsN, hgiN, ← ENNReal.ofReal_mul hlam0, ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) hgi0),
        show lam * gs + (1 - lam) * gi = Rs from hcomb, hR]
      rfl
    · simp only [Kernel.const_apply, hμ, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply]
      rw [Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_notMem hSI]
      simp
    · simp only [Kernel.const_apply, hμ, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply]
      rw [Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_notMem hIS']
      simp
  refine ⟨NS, NI, (isOptN_SFT_iff ht hRS0 hHs_pos NS).2 hNSr,
    (isOptN_ICL_iff ht hRI hHs_pos NI).2 hNIr, ?_, ?_⟩ <;> rw [hlamE]
  · obtain ⟨π, hπ, h1, h2⟩ := hconstr
    exact ⟨π, R, hπ, hRr, h1, h2⟩
  · intro π R' hE
    obtain ⟨π₀, hE₀, -, -⟩ := hconstr
    have hR₀ : (R : ℝ) = Rs := hRr
    set R₀ := R
    have hRR : R' = R₀ := hom_cong_unique p R' R₀ π π₀ hE hE₀
    have hR'r : (R' : ℝ) = Rs := by rw [hRR, hR₀]
    have hR'R : R' = R := by apply NNReal.coe_injective; rw [hR'r, hRr]
    refine ⟨hR'r, ?_⟩
    obtain ⟨hk, hb, hc⟩ := hE
    have hb0 : ∀ᵐ x ∂(π ()), x ∈ (homGame t RI RS p).BR () R' := by
      have h := hb
      rw [show (homGame t RI RS p).typeDist = Measure.dirac () from rfl, ae_dirac_eq] at h
      exact Filter.eventually_pure.1 h
    have hb' : ∀ᵐ x ∂(π ()), x = xS ∨ x = xI := by
      filter_upwards [hb0] with x hx using hBRsub R' hR'R x hx
    haveI := hk.isProbabilityMeasure ()
    have hq1 := mass_two_points (π ()) xS xI hne hb'
    have hint := lintegral_two_points (π ()) xS xI hne hb'
      (fun x => ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)))
    have hcong : ∫⁻ x, ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)) ∂(π ()) = ENNReal.ofReal Rs := by
      have h := hc
      simp only [LSCG.congestion, homGame] at h
      rw [lintegral_dirac] at h
      rw [h, ← hR'r, ENNReal.ofReal_coe_nnreal]
    rw [hcong] at hint
    simp only [xS, xI, rates] at hint
    rw [hgsN, hgiN] at hint
    have hqS : π () {xS} ≠ ⊤ := measure_ne_top _ _
    have hqI : π () {xI} ≠ ⊤ := measure_ne_top _ _
    set a := (π () {xS}).toReal with ha
    set b := (π () {xI}).toReal with hb2
    have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
    have hb0' : 0 ≤ b := ENNReal.toReal_nonneg
    have eS : π () {xS} = ENNReal.ofReal a := (ENNReal.ofReal_toReal hqS).symm
    have eI : π () {xI} = ENNReal.ofReal b := (ENNReal.ofReal_toReal hqI).symm
    rw [eS, eI] at hint hq1
    rw [← ENNReal.ofReal_mul hgs0, ← ENNReal.ofReal_mul hgi0,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_eq_ofReal_iff hRs0 (by positivity)] at hint
    rw [← ENNReal.ofReal_add ha0 hb0', ← ENNReal.ofReal_one,
      ENNReal.ofReal_eq_ofReal_iff (by positivity) zero_le_one] at hq1
    have hint : gs * a + gi * b = Rs := hint.symm
    have hal : a = lam := by
      rw [hlam, eq_div_iff hden.ne']
      have : b = 1 - a := by linarith
      rw [this] at hint; linarith
    refine ⟨?_, ?_⟩
    · show π () {xS} = _; rw [eS, hal]
    · show π () {xI} = _; rw [eI, show b = 1 - lam by linarith]

end Hom

end SFTvsICL

open SFTvsICL SFTvsICL.Hom Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution (t : UserType) (ht : IsFeasibleType t) (RI RS p : ℝ) (hRI : 0 < RI)
    (hRS : RI < RS) (hp : 0 < p) :
    (∀ H : ℝ, 0 < H → ∀ NS NI : ℝ≥0, IsOptN t RI RS .SFT H NS → IsOptN t RI RS .ICL H NI →
        RI * (NI : ℝ) < RS * (NS : ℝ)) ∧
    (∃! H : ℝ, IsWithinFixedPt t RI RS p .SFT H) ∧ (∃! H : ℝ, IsWithinFixedPt t RI RS p .ICL H) ∧
    (∀ HS HI : ℝ, IsWithinFixedPt t RI RS p .SFT HS → IsWithinFixedPt t RI RS p .ICL HI →
        p ≤ HI ∧ HI < HS) ∧
    StrictMonoOn (psi t RI RS) (Ioi 0) ∧
    (t.r < t.d → ∃! H : ℝ, IsSepRoot t RI RS H) ∧
    (t.r < t.d → ∀ HS HI Hsep : ℝ, IsWithinFixedPt t RI RS p .SFT HS →
      IsWithinFixedPt t RI RS p .ICL HI → IsSepRoot t RI RS Hsep →
      ∃ NS NI : ℝ≥0, IsOptN t RI RS .SFT (max HI (min Hsep HS)) NS ∧
        IsOptN t RI RS .ICL (max HI (min Hsep HS)) NI ∧
        (∃ (π : Kernel Unit Action) (R : ℝ≥0), (homGame t RI RS p).IsEquilibrium π R ∧
          (R : ℝ) = Real.sqrt (max HI (min Hsep HS) - p) ∧
          π () {(Alg.SFT, NS)} = ENNReal.ofReal
            ((Real.sqrt (max HI (min Hsep HS) - p) - RI * NI) / (RS * NS - RI * NI)) ∧
          π () {(Alg.ICL, NI)} = ENNReal.ofReal (1 -
            (Real.sqrt (max HI (min Hsep HS) - p) - RI * NI) / (RS * NS - RI * NI))) ∧
        ∀ (π : Kernel Unit Action) (R : ℝ≥0), (homGame t RI RS p).IsEquilibrium π R →
          (R : ℝ) = Real.sqrt (max HI (min Hsep HS) - p) ∧
          π () {(Alg.SFT, NS)} = ENNReal.ofReal
            ((Real.sqrt (max HI (min Hsep HS) - p) - RI * NI) / (RS * NS - RI * NI)) ∧
          π () {(Alg.ICL, NI)} = ENNReal.ofReal (1 -
            (Real.sqrt (max HI (min Hsep HS) - p) - RI * NI) / (RS * NS - RI * NI))) := by
  have hRS0 : 0 < RS := hRI.trans hRS
  have hIS : ∀ HS HI : ℝ, IsWithinFixedPt t RI RS p .SFT HS → IsWithinFixedPt t RI RS p .ICL HI →
      p ≤ HI ∧ HI < HS := by
    intro HS HI hS hI
    rw [fixedPt_SFT_iff ht hRS0 p hp] at hS
    rw [fixedPt_ICL_iff ht hRI p hp] at hI
    refine ⟨by rw [hI.2]; nlinarith [sq_nonneg (gI (t := t) (RI := RI) HI)], ?_⟩
    by_contra hle
    push_neg at hle
    have h1 : gS (t := t) (RS := RS) HI ≤ gS (t := t) (RS := RS) HS :=
      gS_anti ht hRS0 hS.1 hI.1 hle
    have h2 : gI (t := t) (RI := RI) HI < gS (t := t) (RS := RS) HI := demand_lt ht hRI hRS hI.1
    have h3 : 0 ≤ gI (t := t) (RI := RI) HI := mul_nonneg hRI.le (NIf_nonneg HI)
    have h4 : gS (t := t) (RS := RS) HI ^ 2 ≤ gS (t := t) (RS := RS) HS ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    have h5 : gI (t := t) (RI := RI) HI ^ 2 < gS (t := t) (RS := RS) HI ^ 2 :=
      pow_lt_pow_left₀ h2 h3 two_ne_zero
    linarith [hS.2, hI.2]
  have hsep_iff : ∀ H, IsSepRoot t RI RS H ↔ 0 < H ∧ psiR (t := t) (RI := RI) (RS := RS) H = 0 := by
    intro H
    constructor
    · rintro ⟨hH, h0⟩
      rw [psi_eq ht hRI hRS0 hH] at h0
      exact ⟨hH, by exact_mod_cast h0⟩
    · rintro ⟨hH, h0⟩
      refine ⟨hH, ?_⟩
      rw [psi_eq ht hRI hRS0 hH, h0]; rfl
  refine ⟨?_, ?_, ?_, hIS, ?_, ?_, ?_⟩
  · intro H hH NS NI hNS hNI
    rw [(isOptN_SFT_iff ht hRS0 hH NS).1 hNS, (isOptN_ICL_iff ht hRI hH NI).1 hNI]
    exact demand_lt ht hRI hRS hH
  · obtain ⟨H, hH, hu⟩ := fixed_point_aux (gS (t := t) (RS := RS)) (gS_cont hRS0) (gS_anti ht hRS0)
      (fun H hH => mul_nonneg hRS0.le (NSf_pos ht hRS0 hH).le) p hp
    exact ⟨H, (fixedPt_SFT_iff ht hRS0 p hp H).2 hH,
      fun y hy => hu y ((fixedPt_SFT_iff ht hRS0 p hp y).1 hy)⟩
  · obtain ⟨H, hH, hu⟩ := fixed_point_aux (gI (t := t) (RI := RI)) (gI_cont hRI) (gI_anti ht hRI)
      (fun H hH => mul_nonneg hRI.le (NIf_nonneg H)) p hp
    exact ⟨H, (fixedPt_ICL_iff ht hRI p hp H).2 hH,
      fun y hy => hu y ((fixedPt_ICL_iff ht hRI p hp y).1 hy)⟩
  · intro x hx y hy hxy
    rw [psi_eq ht hRI hRS0 hx, psi_eq ht hRI hRS0 hy, EReal.coe_lt_coe_iff]
    exact psiR_strictMono ht hRI hRS hx hy hxy
  · intro hrd
    obtain ⟨H, hH, hu⟩ := psiR_root ht hRI hRS hrd
    exact ⟨H, (hsep_iff H).2 hH, fun y hy => hu y ((hsep_iff y).1 hy)⟩
  · intro _ HS HI Hsep hS hI hsep
    have hlt := (hIS HS HI hS hI).2
    exact part4 ht hRI hRS p hp HS HI Hsep ((fixedPt_SFT_iff ht hRS0 p hp HS).1 hS)
      ((fixedPt_ICL_iff ht hRI p hp HI).1 hI) ((hsep_iff Hsep).1 hsep) hlt
