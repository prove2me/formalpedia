-- Prove2me | solution 1 for BayesOptStop.Scheme.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:33:30.75358+00:00
-- url     : https://prove2.me/submissions/8b94fe89-f6a1-4435-b12e-6597a0f4b459

import Mathlib
import Definitions.hex_78.hex_97.Def_BayesOptStop_Scheme_Martingale

section
namespace BayesOptStop.Scheme.Instance

variable {K m n : ℕ} (I : Instance K m n)

lemma l2_agree_refl (t : ℕ) (ω : Fin n → Fin m) : I.Agree t ω ω := fun _ _ => rfl
lemma l2_agree_symm {t : ℕ} {ω ω' : Fin n → Fin m} (h : I.Agree t ω ω') : I.Agree t ω' ω :=
  fun s hs => (h s hs).symm
lemma l2_agree_trans {t : ℕ} {ω ω' ω'' : Fin n → Fin m} (h : I.Agree t ω ω') (h' : I.Agree t ω' ω'') :
    I.Agree t ω ω'' := fun s hs => (h s hs).trans (h' s hs)
lemma l2_agree_mono {t t' : ℕ} (h : t ≤ t') {ω ω' : Fin n → Fin m} (h' : I.Agree t' ω ω') :
    I.Agree t ω ω' := fun s hs => h' s (lt_of_lt_of_le hs h)

lemma l2_prob_nonneg (hI : I.Valid) (ω : Fin n → Fin m) : 0 ≤ I.prob ω := by
  obtain ⟨_, h2, _, h4, _⟩ := hI
  exact Finset.sum_nonneg fun h _ => mul_nonneg (h2 h) (h4 h ω)

open Classical in
lemma l2_cell_eq {t : ℕ} {ω ω' : Fin n → Fin m} (h : I.Agree t ω ω') :
    Finset.univ.filter (I.Agree t ω) = Finset.univ.filter (I.Agree t ω') := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hx => I.l2_agree_trans (I.l2_agree_symm h) hx, fun hx => I.l2_agree_trans h hx⟩

open Classical in
lemma l2_cylProb_eq {t : ℕ} {ω ω' : Fin n → Fin m} (h : I.Agree t ω ω') :
    I.cylProb t ω = I.cylProb t ω' := by
  unfold Instance.cylProb; rw [I.l2_cell_eq h]

open Classical in
lemma l2_condExp_measurable (f : (Fin n → Fin m) → ℝ) (t : ℕ) : I.Measurable_t t (I.condExp f t) := by
  intro ω ω' h
  unfold Instance.condExp
  rw [I.l2_cell_eq h, I.l2_cylProb_eq h]

open Classical in
lemma l2_prob_le_cylProb (hI : I.Valid) (t : ℕ) (ω : Fin n → Fin m) : I.prob ω ≤ I.cylProb t ω := by
  unfold Instance.cylProb
  exact Finset.single_le_sum (f := I.prob) (fun x _ => I.l2_prob_nonneg hI x)
    (by simp [I.l2_agree_refl])

open Classical in
lemma l2_tower (hI : I.Valid) (f : (Fin n → Fin m) → ℝ) (t : ℕ) (ω : Fin n → Fin m) :
    I.condExp (I.condExp f (t + 1)) t ω = I.condExp f t ω := by
  unfold Instance.condExp
  congr 1
  have step : ∀ a ∈ Finset.univ.filter (I.Agree t ω),
      I.prob a * ((∑ b ∈ Finset.univ.filter (I.Agree (t + 1) a), I.prob b * f b) /
        I.cylProb (t + 1) a) =
      ∑ b ∈ Finset.univ.filter (I.Agree (t + 1) a),
        I.prob a * (I.prob b * f b) / I.cylProb (t + 1) a := by
    intro a _
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  rw [Finset.sum_congr rfl step]
  rw [Finset.sum_comm' (t' := Finset.univ.filter (I.Agree t ω))
    (s' := fun b => Finset.univ.filter (I.Agree (t + 1) b))]
  · refine Finset.sum_congr rfl fun b hb => ?_
    have hC : ∀ a ∈ Finset.univ.filter (I.Agree (t + 1) b),
        I.prob a * (I.prob b * f b) / I.cylProb (t + 1) a =
        I.prob a * (I.prob b * f b) / I.cylProb (t + 1) b := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [I.l2_cylProb_eq ha]
    rw [Finset.sum_congr rfl hC, ← Finset.sum_div, ← Finset.sum_mul]
    have : ∑ a ∈ Finset.univ.filter (I.Agree (t + 1) b), I.prob a = I.cylProb (t + 1) b := rfl
    rw [this]
    by_cases h0 : I.cylProb (t + 1) b = 0
    · have : I.prob b = 0 :=
        le_antisymm (h0 ▸ I.l2_prob_le_cylProb hI (t + 1) b) (I.l2_prob_nonneg hI b)
      simp [this]
    · field_simp
  · intro a b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨I.l2_agree_symm h2, I.l2_agree_trans h1 (I.l2_agree_mono (Nat.le_succ t) h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨I.l2_agree_trans h2 (I.l2_agree_mono (Nat.le_succ t) h1), I.l2_agree_symm h1⟩

open Classical in
lemma l2_condExp_terminal (hI : I.Valid) (M : (Fin n → Fin m) → ℝ) (hM : I.Measurable_t n M)
    (ω : Fin n → Fin m) (hω : 0 < I.prob ω) : I.condExp M n ω = M ω := by
  unfold Instance.condExp
  have hC : 0 < I.cylProb n ω := lt_of_lt_of_le hω (I.l2_prob_le_cylProb hI n ω)
  have : ∑ ω' ∈ Finset.univ.filter (I.Agree n ω), I.prob ω' * M ω' =
      ∑ ω' ∈ Finset.univ.filter (I.Agree n ω), I.prob ω' * M ω := by
    refine Finset.sum_congr rfl fun ω' h => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    rw [hM ω ω' h]
  rw [this, ← Finset.sum_mul]
  have : ∑ ω' ∈ Finset.univ.filter (I.Agree n ω), I.prob ω' = I.cylProb n ω := rfl
  rw [this]; field_simp

lemma l2_fold_ge (f : Fin n → ℝ) (s : Fin n) : f s ≤ Finset.univ.fold max 0 f :=
  (Finset.le_fold_max _).2 (Or.inr ⟨s, Finset.mem_univ s, le_rfl⟩)

lemma l2_X_nonneg (hI : I.Valid) (s : Fin n) (ω : Fin n → Fin m) : 0 ≤ I.X s ω := hI.1 _

lemma l2_M_nonneg (hI : I.Valid) (M : (Fin n → Fin m) → ℝ) (hM : I.IsDualCertificate M)
    (ω : Fin n → Fin m) (hω : 0 < I.prob ω) (hn : 0 < n) : 0 ≤ M ω := by
  have h := hM.2.2 ⟨n - 1, by omega⟩ ω hω
  have e : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by simp; omega
  rw [e] at h
  have h2 : I.doob M n ω = M ω := I.l2_condExp_terminal hI M hM.1 ω hω
  have := I.l2_X_nonneg hI ⟨n - 1, by omega⟩ ω
  linarith

end BayesOptStop.Scheme.Instance

namespace BayesOptStop.Scheme

open Classical in
theorem chk_lemma_2 {K m n : ℕ} (I : Instance K m n) (hI : I.Valid) (hS : I.Standing)
    (M : (Fin n → Fin m) → ℝ) (hM : I.IsDualCertificate M) (α : ℝ) :
    I.IsDualMartingale (I.doob (I.dualUpdate M α)) := by
  refine ⟨⟨fun t _ _ => I.l2_condExp_measurable _ t, fun t _ _ ω _ => I.l2_tower hI _ t ω⟩, ?_⟩
  intro s ω hω
  have hn : 0 < n := Fin.pos s
  set t := s.val + 1 with ht
  have hC : 0 < I.cylProb t ω := lt_of_lt_of_le hω (I.l2_prob_le_cylProb hI t ω)
  have hxz : I.X s ω ≤ I.doob M t ω := hM.2.2 s ω hω
  set x := I.X s ω with hx
  set z := I.doob M t ω with hz
  have hx0 : 0 ≤ x := I.l2_X_nonneg hI s ω
  set r := x / z with hr
  have hrz : x ≤ r * z := by
    rcases (lt_or_eq_of_le (le_trans hx0 hxz)) with hzp | hz0
    · rw [hr, div_mul_cancel₀ _ hzp.ne']
    · rw [← hz0] at hxz ⊢; simp; linarith
  have hterm : ∀ ω' ∈ Finset.univ.filter (I.Agree t ω),
      I.prob ω' * M ω' * r ≤ I.prob ω' * I.dualUpdate M α ω' := by
    intro ω' h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    rcases (I.l2_prob_nonneg hI ω').eq_or_lt with h0 | hp
    · rw [← h0]; simp
    · have hMn := I.l2_M_nonneg hI M hM ω' hp hn
      have hX : I.X s ω' = x := by
        unfold Instance.X
        exact (h s (by omega)).symm
      have hZ : I.doob M (s.val + 1) ω' = z := by
        have := I.l2_condExp_measurable M t ω ω' h
        exact this.symm
      have hρ : r ≤ I.ratioMax (I.doob M) ω' := by
        have := Instance.l2_fold_ge (fun s : Fin n => I.X s ω' / I.doob M (s.val + 1) ω') s
        simp only [hX, hZ] at this
        exact this
      have : r ≤ max (I.ratioMax (I.doob M) ω') α := le_trans hρ (le_max_left _ _)
      unfold Instance.dualUpdate
      have key : M ω' * r ≤ M ω' * max (I.ratioMax (I.doob M) ω') α :=
        mul_le_mul_of_nonneg_left this hMn
      calc I.prob ω' * M ω' * r = I.prob ω' * (M ω' * r) := by ring
        _ ≤ I.prob ω' * (M ω' * max (I.ratioMax (I.doob M) ω') α) :=
          mul_le_mul_of_nonneg_left key hp.le
  have hsum : ∑ ω' ∈ Finset.univ.filter (I.Agree t ω), I.prob ω' * M ω' = z * I.cylProb t ω := by
    rw [hz]; unfold Instance.doob Instance.condExp; field_simp
  have hge : x * I.cylProb t ω ≤
      ∑ ω' ∈ Finset.univ.filter (I.Agree t ω), I.prob ω' * I.dualUpdate M α ω' := by
    calc x * I.cylProb t ω ≤ r * z * I.cylProb t ω := by gcongr
      _ = ∑ ω' ∈ Finset.univ.filter (I.Agree t ω), I.prob ω' * M ω' * r := by
          rw [← Finset.sum_mul, hsum]; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  show x ≤ I.condExp (I.dualUpdate M α) t ω
  unfold Instance.condExp
  rw [le_div_iff₀ hC]
  exact hge

end BayesOptStop.Scheme
end

theorem solution : type_of% @BayesOptStop.Scheme.chk_lemma_2 := @BayesOptStop.Scheme.chk_lemma_2
