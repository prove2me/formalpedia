-- Prove2me | solution 1 for FoundationsRL.StatLearning.proposition_1_improper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:47:48.775853+00:00
-- url     : https://prove2.me/submissions/d84cf913-578e-490b-9930-b5ae4d364168

import Mathlib
import Definitions.hex_63.hex_c8.Def_FoundationsRL_StatLearning_excessLoss
import Definitions.hex_23.hex_08.Def_FoundationsRL_StatLearning_popLoss
import Definitions.hex_e1.hex_a1.Def_FoundationsRL_StatLearning_sqLoss
import Definitions.hex_c7.hex_19.Def_FoundationsRL_StatLearning_logLoss
import Definitions.hex_20.hex_e5.Def_FoundationsRL_StatLearning_dataLaw
import Definitions.hex_30.hex_9c.Def_FoundationsRL_StatLearning_IsCondDensity
import Theorems.hex_e8.hex_60.Thm_FoundationsRL_OnlineLearning_square_loss_exp_concave
open MeasureTheory
universe u v

namespace FoundationsRL.StatLearning.ImpAux

section Generic

variable {Z : Type*} [MeasurableSpace Z]

lemma update_mp (M : Measure Z) [IsProbabilityMeasure M] {T : ℕ} (t : Fin T) :
    MeasurePreserving (fun p : (Fin T → Z) × Z => Function.update p.1 t p.2)
      ((Measure.pi fun _ => M).prod M) (Measure.pi fun _ => M) := by
  refine ⟨measurable_update', ?_⟩
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hset : (fun p : (Fin T → Z) × Z => Function.update p.1 t p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Function.update s t Set.univ) ×ˢ s t := by
    ext ⟨D, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h t⟩
      by_cases hi : i = t
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = t
      · subst hi; simpa using h2
      · simpa [Function.update_of_ne hi] using h1 i
  rw [hset, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun i => M (s i)) (Finset.mem_univ t),
    ← Finset.mul_prod_erase Finset.univ (fun i => M (Function.update s t Set.univ i))
      (Finset.mem_univ t)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma o2b (M : Measure Z) [IsProbabilityMeasure M] {T : ℕ} (t : Fin T)
    (φ : (Fin T → Z) → Z → ℝ) (hφm : Measurable (fun p : (Fin T → Z) × Z => φ p.1 p.2))
    (hφi : Integrable (fun p : (Fin T → Z) × Z => φ p.1 p.2) ((Measure.pi fun _ => M).prod M))
    (hdep : ∀ D z, φ (Function.update D t z) = φ D) :
    Integrable (fun D => φ D (D t)) (Measure.pi fun _ => M) ∧
    ∫ D, φ D (D t) ∂(Measure.pi fun _ => M) =
      ∫ D, ∫ z, φ D z ∂M ∂(Measure.pi fun _ => M) := by
  have hmp := update_mp M t
  have hgm : Measurable (fun D : Fin T → Z => φ D (D t)) :=
    hφm.comp (measurable_id.prodMk (measurable_pi_apply t))
  have hcomp : (fun D : Fin T → Z => φ D (D t)) ∘
      (fun p : (Fin T → Z) × Z => Function.update p.1 t p.2) = fun p => φ p.1 p.2 := by
    funext p; simp [hdep]
  constructor
  · rw [← hmp.map_eq]
    refine (integrable_map_measure hgm.aestronglyMeasurable hmp.measurable.aemeasurable).2 ?_
    rw [hcomp]; exact hφi
  · rw [← integral_prod _ hφi]
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable hgm.aestronglyMeasurable]
    exact congrArg (fun g => ∫ p, g p ∂((Measure.pi fun _ => M).prod M)) hcomp

lemma ae_coords (M : Measure Z) [IsProbabilityMeasure M] {T : ℕ} {P : Z → Prop}
    (h : ∀ᵐ z ∂M, P z) : ∀ᵐ D ∂(Measure.pi fun _ : Fin T => M), ∀ s, P (D s) :=
  ae_all_iff.2 fun _ => Measure.tendsto_eval_ae_ae.eventually h

lemma ae_snd' (M : Measure Z) [IsProbabilityMeasure M] {T : ℕ} {P : Z → Prop}
    (h : ∀ᵐ z ∂M, P z) : ∀ᵐ p ∂((Measure.pi fun _ : Fin T => M).prod M), P p.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

/-- The first `k` indices. -/
def pre (T k : ℕ) : Finset (Fin T) := Finset.univ.filter (fun s => s.val < k)

lemma pre_succ {T : ℕ} (t : Fin T) : pre T (t.val + 1) = insert t (pre T t.val) := by
  ext s; simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact Or.inr h
    · exact Or.inl (Fin.ext h)
  · rintro (h | h)
    · subst h; omega
    · omega

lemma not_mem_pre {T : ℕ} (t : Fin T) : t ∉ pre T t.val := by simp [pre]

lemma pre_T (T : ℕ) : pre T T = Finset.univ := by
  ext s; simp [pre, s.isLt]

lemma pre_zero (T : ℕ) : pre T 0 = ∅ := by
  ext s; simp [pre]

lemma update_pre {W : Type*} {T : ℕ} (t : Fin T) (D : Fin T → W) (z : W) :
    ∀ s ∈ pre T t.val, Function.update D t z s = D s := by
  intro s hs
  have : s ≠ t := by
    intro h; subst h; exact not_mem_pre s hs
  exact Function.update_of_ne this _ _

lemma telescope (T : ℕ) (g : ℕ → ℝ) :
    ∑ t : Fin T, (g t.val - g (t.val + 1)) = g 0 - g T := by
  rw [Fin.sum_univ_eq_sum_range (fun k => g k - g (k + 1)) T, Finset.sum_range_sub']

end Generic

/-! ## Square loss: averaged exponential weights with `η = 1/2`, online-to-batch -/

section Square

variable {X : Type*}

noncomputable def sqCum {T : ℕ} (f : X → ℝ) (D : Fin T → X × ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ pre T k, (f (D s).1 - (D s).2) ^ 2

noncomputable def sqW {T : ℕ} (f : X → ℝ) (D : Fin T → X × ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(1 / 2) * sqCum f D k)

noncomputable def sqPot {T : ℕ} (F : Finset (X → ℝ)) (D : Fin T → X × ℝ) (k : ℕ) : ℝ :=
  ∑ f ∈ F, sqW f D k

noncomputable def sqPred {T : ℕ} (F : Finset (X → ℝ)) (D : Fin T → X × ℝ) (k : ℕ) (x : X) : ℝ :=
  ∑ f ∈ F, (sqW f D k / sqPot F D k) * f x

noncomputable def sqAlg {T : ℕ} (F : Finset (X → ℝ)) (D : Fin T → X × ℝ) (x : X) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, sqPred F D t.val x

lemma sqPot_pos {T : ℕ} {F : Finset (X → ℝ)} (hF : F.Nonempty) (D : Fin T → X × ℝ) (k : ℕ) :
    0 < sqPot F D k :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) hF

lemma sq_weights_sum {T : ℕ} {F : Finset (X → ℝ)} (hF : F.Nonempty) (D : Fin T → X × ℝ) (k : ℕ) :
    ∑ f ∈ F, sqW f D k / sqPot F D k = 1 := by
  rw [← Finset.sum_div]; exact div_self (sqPot_pos hF D k).ne'

lemma sqPred_mem {T : ℕ} {F : Finset (X → ℝ)} (hF : F.Nonempty)
    (hrange : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (D : Fin T → X × ℝ) (k : ℕ) (x : X) :
    sqPred F D k x ∈ Set.Icc (0 : ℝ) 1 := by
  have hw : ∀ f ∈ F, 0 ≤ sqW f D k / sqPot F D k :=
    fun f _ => div_nonneg (Real.exp_pos _).le (sqPot_pos hF D k).le
  constructor
  · exact Finset.sum_nonneg fun f hf => mul_nonneg (hw f hf) (hrange f hf x).1
  · calc sqPred F D k x ≤ ∑ f ∈ F, sqW f D k / sqPot F D k * 1 :=
          Finset.sum_le_sum fun f hf => mul_le_mul_of_nonneg_left (hrange f hf x).2 (hw f hf)
      _ = 1 := by simp only [mul_one]; exact sq_weights_sum hF D k

lemma sqAlg_mem {T : ℕ} (hT : 0 < T) {F : Finset (X → ℝ)} (hF : F.Nonempty)
    (hrange : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (D : Fin T → X × ℝ) (x : X) :
    sqAlg F D x ∈ Set.Icc (0 : ℝ) 1 := by
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  unfold sqAlg
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => (sqPred_mem hF hrange D _ x).1)
  · have : ∑ t : Fin T, sqPred F D t.val x ≤ T := by
      calc ∑ t : Fin T, sqPred F D t.val x ≤ ∑ _t : Fin T, (1:ℝ) :=
            Finset.sum_le_sum fun t _ => (sqPred_mem hF hrange D _ x).2
        _ = T := by simp
    calc 1 / (T:ℝ) * ∑ t : Fin T, sqPred F D t.val x ≤ 1 / T * T :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := by field_simp

lemma sqW_succ {T : ℕ} (f : X → ℝ) (D : Fin T → X × ℝ) (t : Fin T) :
    sqW f D (t.val + 1) = sqW f D t.val * Real.exp (-(1 / 2) * (f (D t).1 - (D t).2) ^ 2) := by
  unfold sqW sqCum
  rw [pre_succ, Finset.sum_insert (not_mem_pre t), ← Real.exp_add]; ring_nf

lemma sqCum_update {T : ℕ} (f : X → ℝ) (D : Fin T → X × ℝ) (t : Fin T) (z : X × ℝ) :
    sqCum f (Function.update D t z) t.val = sqCum f D t.val := by
  unfold sqCum
  exact Finset.sum_congr rfl fun s hs => by rw [update_pre t D z s hs]

lemma sqPred_update {T : ℕ} (F : Finset (X → ℝ)) (D : Fin T → X × ℝ) (t : Fin T) (z : X × ℝ) :
    sqPred F (Function.update D t z) t.val = sqPred F D t.val := by
  funext x
  simp only [sqPred, sqPot, sqW, sqCum_update]

lemma sq_step {T : ℕ} {F : Finset (X → ℝ)} (hF : F.Nonempty)
    (hrange : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (D : Fin T → X × ℝ) (t : Fin T)
    (hy : (D t).2 ∈ Set.Icc (0 : ℝ) 1) :
    (sqPred F D t.val (D t).1 - (D t).2) ^ 2 ≤
      2 * (Real.log (sqPot F D t.val) - Real.log (sqPot F D (t.val + 1))) := by
  have hP := sqPot_pos hF D t.val
  have hP1 := sqPot_pos hF D (t.val + 1)
  have hconc := FoundationsRL.OnlineLearning.square_loss_exp_concave (D t).2 hy
  have hJ := hconc.le_map_sum (t := F) (w := fun f => sqW f D t.val / sqPot F D t.val)
    (p := fun f => f (D t).1)
    (fun f _ => div_nonneg (Real.exp_pos _).le hP.le) (sq_weights_sum hF D t.val)
    (fun f hf => hrange f hf _)
  simp only [smul_eq_mul, FoundationsRL.OnlineLearning.squareLoss] at hJ
  have hL : ∑ f ∈ F, sqW f D t.val / sqPot F D t.val *
      Real.exp (-(1 / 2) * (f (D t).1 - (D t).2) ^ 2) = sqPot F D (t.val + 1) / sqPot F D t.val := by
    unfold sqPot
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [sqW_succ]; ring
  rw [hL] at hJ
  have hR : ∑ f ∈ F, sqW f D t.val / sqPot F D t.val * f (D t).1 = sqPred F D t.val (D t).1 := rfl
  rw [hR] at hJ
  have hlog := Real.log_le_log (div_pos hP1 hP) hJ
  rw [Real.log_exp, Real.log_div hP1.ne' hP.ne'] at hlog
  linarith

lemma sq_regret {T : ℕ} {F : Finset (X → ℝ)} (hF : F.Nonempty)
    (hrange : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (D : Fin T → X × ℝ)
    (hy : ∀ s, (D s).2 ∈ Set.Icc (0 : ℝ) 1) {fs : X → ℝ} (hfs : fs ∈ F) :
    ∑ t : Fin T, (sqPred F D t.val (D t).1 - (D t).2) ^ 2 ≤
      2 * Real.log F.card + ∑ s : Fin T, (fs (D s).1 - (D s).2) ^ 2 := by
  calc ∑ t : Fin T, (sqPred F D t.val (D t).1 - (D t).2) ^ 2
      ≤ ∑ t : Fin T, 2 * (Real.log (sqPot F D t.val) - Real.log (sqPot F D (t.val + 1))) :=
        Finset.sum_le_sum fun t _ => sq_step hF hrange D t (hy t)
    _ = 2 * (Real.log (sqPot F D 0) - Real.log (sqPot F D T)) := by
        rw [← Finset.mul_sum, telescope T (fun k => Real.log (sqPot F D k))]
    _ ≤ 2 * Real.log F.card + ∑ s : Fin T, (fs (D s).1 - (D s).2) ^ 2 := by
        have h0 : sqPot F D 0 = F.card := by
          simp [sqPot, sqW, sqCum, pre_zero]
        have hT' : sqW fs D T ≤ sqPot F D T :=
          Finset.single_le_sum (f := fun f => sqW f D T) (fun _ _ => (Real.exp_pos _).le) hfs
        have hl := Real.log_le_log (Real.exp_pos _) hT'
        simp only [sqW, sqCum, pre_T] at hl
        rw [Real.log_exp] at hl
        rw [h0]
        linarith

lemma sqCum_meas {T : ℕ} {f : X → ℝ} [MeasurableSpace X] (hf : Measurable f) (k : ℕ) :
    Measurable (fun D : Fin T → X × ℝ => sqCum f D k) := by
  unfold sqCum
  refine Finset.measurable_sum _ fun s _ => ?_
  exact ((hf.comp (measurable_fst.comp (measurable_pi_apply s))).sub
    (measurable_snd.comp (measurable_pi_apply s))).pow_const 2

lemma sqPred_meas {T : ℕ} [MeasurableSpace X] {F : Finset (X → ℝ)}
    (hmeas : ∀ f ∈ F, Measurable f) (k : ℕ) :
    Measurable (fun p : (Fin T → X × ℝ) × X => sqPred F p.1 k p.2) := by
  unfold sqPred
  refine Finset.measurable_sum _ fun f hf => ?_
  have hW : Measurable (fun D : Fin T → X × ℝ => sqW f D k) :=
    Real.measurable_exp.comp ((sqCum_meas (hmeas f hf) k).const_mul _)
  have hP : Measurable (fun D : Fin T → X × ℝ => sqPot F D k) := by
    unfold sqPot
    exact Finset.measurable_sum _ fun g hg =>
      Real.measurable_exp.comp ((sqCum_meas (hmeas g hg) k).const_mul _)
  exact ((hW.comp measurable_fst).div (hP.comp measurable_fst)).mul ((hmeas f hf).comp measurable_snd)

lemma sqAlg_meas {T : ℕ} [MeasurableSpace X] {F : Finset (X → ℝ)}
    (hmeas : ∀ f ∈ F, Measurable f) :
    Measurable (fun p : (Fin T → X × ℝ) × X => sqAlg F p.1 p.2) := by
  unfold sqAlg
  exact (Finset.measurable_sum _ fun t _ => sqPred_meas hmeas t.val).const_mul _

lemma sq_jensen {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (y : ℝ) :
    ((1 / (T : ℝ)) * ∑ t, a t - y) ^ 2 ≤ (1 / (T : ℝ)) * ∑ t, (a t - y) ^ 2 := by
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have e : (1 / (T : ℝ)) * ∑ t, a t - y = (1 / (T : ℝ)) * ∑ t, (a t - y) := by
    rw [Finset.sum_sub_distrib]; simp; field_simp
  rw [e, mul_pow]
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin T))) (f := fun t => a t - y)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  calc (1 / (T:ℝ)) ^ 2 * (∑ t, (a t - y)) ^ 2 ≤ (1 / (T:ℝ)) ^ 2 * (T * ∑ t, (a t - y) ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

theorem sq_part {X : Type*} [MeasurableSpace X] (F : Finset (X → ℝ)) (hF : F.Nonempty)
    (hmeas : ∀ f ∈ F, Measurable f) (hrange : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (T : ℕ) (hT : 0 < T) (M : Measure (X × ℝ)) [IsProbabilityMeasure M]
    (hy : ∀ᵐ z ∂M, z.2 ∈ Set.Icc (0 : ℝ) 1) :
    ∫ D, excessLoss M sqLoss F hF (sqAlg F D) ∂(dataLaw M T) ≤ 2 * Real.log F.card / T := by
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  obtain ⟨fs, hfs, hmin⟩ := Finset.exists_mem_eq_inf' hF (popLoss M sqLoss)
  set P : Measure (Fin T → X × ℝ) := Measure.pi fun _ => M with hPdef
  have hdl : dataLaw M T = P := rfl
  rw [hdl]
  -- per-round losses
  let φ : Fin T → (Fin T → X × ℝ) → X × ℝ → ℝ := fun t D z => (sqPred F D t.val z.1 - z.2) ^ 2
  have hφm : ∀ t, Measurable (fun p : (Fin T → X × ℝ) × (X × ℝ) => φ t p.1 p.2) := fun t =>
    (((sqPred_meas hmeas t.val).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      (measurable_snd.comp measurable_snd)).pow_const 2
  have hbd : ∀ a y : ℝ, a ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → (a - y) ^ 2 ∈ Set.Icc (0:ℝ) 1 := by
    intro a y ha hy
    exact ⟨sq_nonneg _, by nlinarith [ha.1, ha.2, hy.1, hy.2]⟩
  have hφi : ∀ t, Integrable (fun p : (Fin T → X × ℝ) × (X × ℝ) => φ t p.1 p.2) (P.prod M) := by
    intro t
    refine Integrable.of_mem_Icc 0 1 (hφm t).aemeasurable ?_
    filter_upwards [ae_snd' (T := T) M hy] with p hp
    exact hbd _ _ (sqPred_mem hF hrange _ _ _) hp
  have hdep : ∀ t D z, φ t (Function.update D t z) = φ t D := by
    intro t D z; funext z'; simp only [φ, sqPred_update]
  have ho := fun t => o2b M t (φ t) (hφm t) (hφi t) (hdep t)
  -- comparator
  let ψ : Fin T → (Fin T → X × ℝ) → X × ℝ → ℝ := fun _ _ z => (fs z.1 - z.2) ^ 2
  have hψm : ∀ t, Measurable (fun p : (Fin T → X × ℝ) × (X × ℝ) => ψ t p.1 p.2) := fun t =>
    ((((hmeas fs hfs).comp (measurable_fst.comp measurable_snd))).sub
      (measurable_snd.comp measurable_snd)).pow_const 2
  have hψi : ∀ t, Integrable (fun p : (Fin T → X × ℝ) × (X × ℝ) => ψ t p.1 p.2) (P.prod M) := by
    intro t
    refine Integrable.of_mem_Icc 0 1 (hψm t).aemeasurable ?_
    filter_upwards [ae_snd' (T := T) M hy] with p hp
    exact hbd _ _ (hrange fs hfs _) hp
  have hoψ := fun t => o2b M t (ψ t) (hψm t) (hψi t) (fun _ _ => rfl)
  have hψval : ∀ t, ∫ D, ψ t D (D t) ∂P = popLoss M sqLoss fs := by
    intro t
    rw [(hoψ t).2]
    simp only [ψ, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rfl
  -- algorithm loss
  have hGm : Measurable (fun p : (Fin T → X × ℝ) × (X × ℝ) => (sqAlg F p.1 p.2.1 - p.2.2) ^ 2) :=
    (((sqAlg_meas hmeas).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      (measurable_snd.comp measurable_snd)).pow_const 2
  have hGi : Integrable (fun p : (Fin T → X × ℝ) × (X × ℝ) => (sqAlg F p.1 p.2.1 - p.2.2) ^ 2)
      (P.prod M) := by
    refine Integrable.of_mem_Icc 0 1 hGm.aemeasurable ?_
    filter_upwards [ae_snd' (T := T) M hy] with p hp
    exact hbd _ _ (sqAlg_mem hT hF hrange _ _) hp
  have hpop : Integrable (fun D => popLoss M sqLoss (sqAlg F D)) P := hGi.integral_prod_left
  have hφz : ∀ t D, Integrable (fun z => φ t D z) M := by
    intro t D
    refine Integrable.of_mem_Icc 0 1
      ((hφm t).comp (measurable_const.prodMk measurable_id)).aemeasurable ?_
    filter_upwards [hy] with z hz
    exact hbd _ _ (sqPred_mem hF hrange _ _ _) hz
  have hpt : ∀ D, popLoss M sqLoss (sqAlg F D) ≤ (1 / (T:ℝ)) * ∑ t, ∫ z, φ t D z ∂M := by
    intro D
    rw [← integral_finsetSum _ (fun t _ => hφz t D), ← integral_const_mul]
    unfold popLoss sqLoss
    refine integral_mono ?_ (((integrable_finsetSum _ (fun t _ => hφz t D))).const_mul _)
      (fun z => sq_jensen hT (fun t => sqPred F D t.val z.1) z.2)
    exact Integrable.of_mem_Icc 0 1
        (hGm.comp (measurable_const.prodMk measurable_id)).aemeasurable
        (by filter_upwards [hy] with z hz; exact hbd _ _ (sqAlg_mem hT hF hrange _ _) hz)
  have hint1 : Integrable (fun D => (1 / (T:ℝ)) * ∑ t, ∫ z, φ t D z ∂M) P :=
    (integrable_finsetSum _ fun t _ => (hφi t).integral_prod_left).const_mul _
  have hreg : ∀ᵐ D ∂P, ∑ t, φ t D (D t) ≤ 2 * Real.log F.card + ∑ t, ψ t D (D t) := by
    filter_upwards [ae_coords (T := T) M hy] with D hD
    exact sq_regret hF hrange D hD hfs
  calc ∫ D, excessLoss M sqLoss F hF (sqAlg F D) ∂P
      = ∫ D, popLoss M sqLoss (sqAlg F D) ∂P - popLoss M sqLoss fs := by
        unfold excessLoss
        rw [hmin, integral_sub hpop (integrable_const _)]
        simp
    _ ≤ ∫ D, (1 / (T:ℝ)) * ∑ t, ∫ z, φ t D z ∂M ∂P - popLoss M sqLoss fs := by
        exact sub_le_sub_right (integral_mono hpop hint1 hpt) _
    _ = (1 / (T:ℝ)) * ∫ D, ∑ t, φ t D (D t) ∂P - popLoss M sqLoss fs := by
        rw [integral_const_mul, integral_finsetSum _ (fun t _ => (hφi t).integral_prod_left),
          integral_finsetSum _ (fun t _ => (ho t).1)]
        congr 2
        exact Finset.sum_congr rfl fun t _ => ((ho t).2).symm
    _ ≤ (1 / (T:ℝ)) * ∫ D, (2 * Real.log F.card + ∑ t, ψ t D (D t)) ∂P - popLoss M sqLoss fs := by
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left
          (integral_mono_ae (integrable_finsetSum _ (fun t _ => (ho t).1))
          ((integrable_const _).add (integrable_finsetSum _ (fun t _ => (hoψ t).1))) hreg)
          (by positivity)) _
    _ = 2 * Real.log F.card / T := by
        rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun t _ => (hoψ t).1)),
          integral_finsetSum _ (fun t _ => (hoψ t).1), Finset.sum_congr rfl (fun t _ => hψval t)]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring

end Square

/-! ## Log loss: Bayes mixture smoothed by the uniform mixture, online-to-batch -/

section Log

variable {X Y : Type*}

noncomputable def lik {T : ℕ} (f : X → Y → ℝ) (D : Fin T → X × Y) (k : ℕ) : ℝ :=
  ∏ s ∈ pre T k, f (D s).1 (D s).2

noncomputable def likSum {T : ℕ} (F : Finset (X → Y → ℝ)) (D : Fin T → X × Y) (k : ℕ) : ℝ :=
  ∑ f ∈ F, lik f D k

noncomputable def post {T : ℕ} (F : Finset (X → Y → ℝ)) (f : X → Y → ℝ) (D : Fin T → X × Y)
    (k : ℕ) : ℝ :=
  if 0 < likSum F D k then lik f D k / likSum F D k else 1 / (F.card : ℝ)

noncomputable def gam (T : ℕ) : ℝ := 1 / ((T : ℝ) + 1)

noncomputable def mixW {T : ℕ} (F : Finset (X → Y → ℝ)) (f : X → Y → ℝ) (D : Fin T → X × Y)
    (k : ℕ) : ℝ :=
  (1 - gam T) * post F f D k + gam T / (F.card : ℝ)

noncomputable def logPred {T : ℕ} (F : Finset (X → Y → ℝ)) (D : Fin T → X × Y) (k : ℕ)
    (x : X) (y : Y) : ℝ :=
  ∑ f ∈ F, mixW F f D k * f x y

noncomputable def logAlg {T : ℕ} (F : Finset (X → Y → ℝ)) (D : Fin T → X × Y) (x : X) (y : Y) :
    ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, logPred F D t.val x y

noncomputable def betaW {T : ℕ} (F : Finset (X → Y → ℝ)) (f : X → Y → ℝ) (D : Fin T → X × Y) :
    ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, mixW F f D t.val

lemma gam_pos (T : ℕ) : 0 < gam T := by unfold gam; positivity
lemma gam_lt_one {T : ℕ} (hT : 0 < T) : gam T < 1 := by
  unfold gam
  have : (1:ℝ) < T + 1 := by
    have : (1:ℝ) ≤ T := by exact_mod_cast hT
    linarith
  rw [div_lt_one (by positivity)]; exact this

lemma logAlg_eq {T : ℕ} (F : Finset (X → Y → ℝ)) (D : Fin T → X × Y) (x : X) (y : Y) :
    logAlg F D x y = ∑ f ∈ F, betaW F f D * f x y := by
  unfold logAlg betaW logPred
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [mul_assoc, Finset.sum_mul]

section Weights

variable {T : ℕ} {F : Finset (X → Y → ℝ)} (hF : F.Nonempty)
  (hnn : ∀ f ∈ F, ∀ x y, 0 ≤ f x y)
include hF hnn

lemma lik_nonneg {f : X → Y → ℝ} (hf : f ∈ F) (D : Fin T → X × Y) (k : ℕ) : 0 ≤ lik f D k :=
  Finset.prod_nonneg fun s _ => hnn f hf _ _

lemma post_nonneg (f : X → Y → ℝ) (hf : f ∈ F) (D : Fin T → X × Y) (k : ℕ) : 0 ≤ post F f D k := by
  unfold post
  split_ifs with h
  · exact div_nonneg (lik_nonneg hF hnn hf D k) h.le
  · positivity

lemma post_sum (D : Fin T → X × Y) (k : ℕ) : ∑ f ∈ F, post F f D k = 1 := by
  have hc : (0:ℝ) < F.card := by exact_mod_cast hF.card_pos
  unfold post
  split_ifs with h
  · rw [← Finset.sum_div]; exact div_self h.ne'
  · rw [Finset.sum_const, nsmul_eq_mul]; field_simp

lemma mixW_ge (f : X → Y → ℝ) (hf : f ∈ F) (D : Fin T → X × Y) (k : ℕ) (hT : 0 < T) :
    gam T / F.card ≤ mixW F f D k := by
  unfold mixW
  have := mul_nonneg (sub_nonneg.2 (gam_lt_one hT).le) (post_nonneg hF hnn f hf D k)
  linarith

lemma mixW_sum (D : Fin T → X × Y) (k : ℕ) : ∑ f ∈ F, mixW F f D k = 1 := by
  have hc : (0:ℝ) < F.card := by exact_mod_cast hF.card_pos
  unfold mixW
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, post_sum hF hnn, Finset.sum_const, nsmul_eq_mul]
  field_simp; ring

lemma betaW_ge (f : X → Y → ℝ) (hf : f ∈ F) (D : Fin T → X × Y) (hT : 0 < T) :
    gam T / F.card ≤ betaW F f D := by
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  unfold betaW
  have : ∑ _t : Fin T, gam T / F.card ≤ ∑ t : Fin T, mixW F f D t.val :=
    Finset.sum_le_sum fun t _ => mixW_ge hF hnn f hf D t.val hT
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  calc gam T / F.card = 1 / (T:ℝ) * (T * (gam T / F.card)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

lemma betaW_sum (D : Fin T → X × Y) (hT : 0 < T) : ∑ f ∈ F, betaW F f D = 1 := by
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  unfold betaW
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [mixW_sum hF hnn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  field_simp

lemma conv_bounds (c : (X → Y → ℝ) → ℝ) (hc0 : ∀ f ∈ F, 0 ≤ c f) (hc1 : ∑ f ∈ F, c f = 1)
    {fs : X → Y → ℝ} (hfs : fs ∈ F) (κ : ℝ) (hκ : κ ≤ c fs) (x : X) (y : Y) :
    κ * fs x y ≤ ∑ f ∈ F, c f * f x y ∧ ∑ f ∈ F, c f * f x y ≤ ∑ f ∈ F, f x y := by
  constructor
  · calc κ * fs x y ≤ c fs * fs x y := mul_le_mul_of_nonneg_right hκ (hnn fs hfs x y)
      _ ≤ ∑ f ∈ F, c f * f x y :=
        Finset.single_le_sum (f := fun f => c f * f x y)
          (fun f hf => mul_nonneg (hc0 f hf) (hnn f hf x y)) hfs
  · refine Finset.sum_le_sum fun f hf => ?_
    have hle : c f ≤ 1 := hc1 ▸ Finset.single_le_sum (f := c) hc0 hf
    calc c f * f x y ≤ 1 * f x y := mul_le_mul_of_nonneg_right hle (hnn f hf x y)
      _ = f x y := one_mul _

lemma logPred_bounds (hT : 0 < T) {fs : X → Y → ℝ} (hfs : fs ∈ F) (D : Fin T → X × Y) (k : ℕ)
    (x : X) (y : Y) :
    gam T / F.card * fs x y ≤ logPred F D k x y ∧ logPred F D k x y ≤ ∑ f ∈ F, f x y :=
  conv_bounds hF hnn (fun f => mixW F f D k)
    (fun f hf => le_trans (by have := gam_pos T; positivity) (mixW_ge hF hnn f hf D k hT))
    (mixW_sum hF hnn D k) hfs _ (mixW_ge hF hnn fs hfs D k hT) x y

lemma logAlg_bounds (hT : 0 < T) {fs : X → Y → ℝ} (hfs : fs ∈ F) (D : Fin T → X × Y)
    (x : X) (y : Y) :
    gam T / F.card * fs x y ≤ logAlg F D x y ∧ logAlg F D x y ≤ ∑ f ∈ F, f x y := by
  rw [logAlg_eq]
  exact conv_bounds hF hnn (fun f => betaW F f D)
    (fun f hf => le_trans (by have := gam_pos T; positivity) (betaW_ge hF hnn f hf D hT))
    (betaW_sum hF hnn D hT) hfs _ (betaW_ge hF hnn fs hfs D hT) x y

lemma log_dom (hT : 0 < T) {fs : X → Y → ℝ} (hfs : fs ∈ F) (x : X) (y : Y) (hpos : 0 < fs x y)
    (q : ℝ) (hq1 : gam T / F.card * fs x y ≤ q) (hq2 : q ≤ ∑ f ∈ F, f x y) :
    0 < q ∧ |Real.log q| ≤ |Real.log (gam T / F.card)| + |Real.log (fs x y)| +
      Real.log F.card + ∑ f ∈ F, max 0 (Real.log (f x y)) := by
  have hc : (0:ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hκ : 0 < gam T / F.card := div_pos (gam_pos T) hc
  have hq : 0 < q := lt_of_lt_of_le (mul_pos hκ hpos) hq1
  refine ⟨hq, ?_⟩
  set S := ∑ f ∈ F, max 0 (Real.log (f x y))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hfle : ∀ f ∈ F, f x y ≤ Real.exp S := by
    intro f hf
    have h1 : max 0 (Real.log (f x y)) ≤ S :=
      Finset.single_le_sum (f := fun f => max 0 (Real.log (f x y)))
        (fun _ _ => le_max_left _ _) hf
    rcases (hnn f hf x y).eq_or_lt with h0 | h0
    · rw [← h0]; exact (Real.exp_pos _).le
    · calc f x y = Real.exp (Real.log (f x y)) := (Real.exp_log h0).symm
        _ ≤ Real.exp S := Real.exp_le_exp.2 ((le_max_right _ _).trans h1)
  have hsum : ∑ f ∈ F, f x y ≤ F.card * Real.exp S := by
    calc ∑ f ∈ F, f x y ≤ ∑ _f ∈ F, Real.exp S := Finset.sum_le_sum hfle
      _ = F.card * Real.exp S := by rw [Finset.sum_const, nsmul_eq_mul]
  have hup : Real.log q ≤ Real.log F.card + S := by
    calc Real.log q ≤ Real.log (F.card * Real.exp S) := Real.log_le_log hq (hq2.trans hsum)
      _ = Real.log F.card + S := by rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlow : Real.log (gam T / F.card) + Real.log (fs x y) ≤ Real.log q := by
    rw [← Real.log_mul hκ.ne' hpos.ne']; exact Real.log_le_log (mul_pos hκ hpos) hq1
  have hlogc : 0 ≤ Real.log F.card := Real.log_nonneg (by exact_mod_cast hF.card_pos)
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log (gam T / F.card))
    have := neg_abs_le (Real.log (fs x y))
    linarith
  · have := abs_nonneg (Real.log (gam T / F.card))
    have := abs_nonneg (Real.log (fs x y))
    linarith

end Weights

lemma lik_succ {T : ℕ} (f : X → Y → ℝ) (D : Fin T → X × Y) (t : Fin T) :
    lik f D (t.val + 1) = lik f D t.val * f (D t).1 (D t).2 := by
  unfold lik
  rw [pre_succ, Finset.prod_insert (not_mem_pre t), mul_comm]

lemma lik_update {T : ℕ} (f : X → Y → ℝ) (D : Fin T → X × Y) (t : Fin T) (z : X × Y) :
    lik f (Function.update D t z) t.val = lik f D t.val := by
  unfold lik
  exact Finset.prod_congr rfl fun s hs => by rw [update_pre t D z s hs]

lemma logPred_update {T : ℕ} (F : Finset (X → Y → ℝ)) (D : Fin T → X × Y) (t : Fin T)
    (z : X × Y) : logPred F (Function.update D t z) t.val = logPred F D t.val := by
  funext x y
  unfold logPred mixW post likSum
  simp only [lik_update]

lemma log_regret {T : ℕ} (hT : 0 < T) {F : Finset (X → Y → ℝ)} (hF : F.Nonempty)
    (hnn : ∀ f ∈ F, ∀ x y, 0 ≤ f x y) {fs : X → Y → ℝ} (hfs : fs ∈ F) (D : Fin T → X × Y)
    (hD : ∀ s, 0 < fs (D s).1 (D s).2) :
    ∑ t : Fin T, -Real.log (logPred F D t.val (D t).1 (D t).2) ≤
      1 + Real.log F.card + ∑ s : Fin T, -Real.log (fs (D s).1 (D s).2) := by
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have hlikfs : ∀ k, 0 < lik fs D k := fun k => Finset.prod_pos fun s _ => hD s
  have hW : ∀ k, 0 < likSum F D k := fun k =>
    lt_of_lt_of_le (hlikfs k) (Finset.single_le_sum (f := fun f => lik f D k)
      (fun f hf => lik_nonneg hF hnn hf D k) hfs)
  have hg := gam_lt_one hT
  have hg0 := gam_pos T
  have hstep : ∀ t : Fin T, -Real.log (logPred F D t.val (D t).1 (D t).2) ≤
      -Real.log (1 - gam T) + (Real.log (likSum F D t.val) - Real.log (likSum F D (t.val + 1))) := by
    intro t
    have hmix : (1 - gam T) * (likSum F D (t.val + 1) / likSum F D t.val) ≤
        logPred F D t.val (D t).1 (D t).2 := by
      have e : likSum F D (t.val + 1) / likSum F D t.val =
          ∑ f ∈ F, post F f D t.val * f (D t).1 (D t).2 := by
        unfold likSum
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [lik_succ]
        unfold post
        rw [if_pos (hW t.val)]
        unfold likSum
        ring
      rw [e, Finset.mul_sum]
      unfold logPred mixW
      refine Finset.sum_le_sum fun f hf => ?_
      have := hnn f hf (D t).1 (D t).2
      have : 0 ≤ gam T / F.card * f (D t).1 (D t).2 := by positivity
      nlinarith
    have hpos : 0 < (1 - gam T) * (likSum F D (t.val + 1) / likSum F D t.val) :=
      mul_pos (by linarith) (div_pos (hW _) (hW _))
    have := Real.log_le_log hpos hmix
    rw [Real.log_mul (by linarith) (div_pos (hW _) (hW _)).ne',
      Real.log_div (hW _).ne' (hW _).ne'] at this
    linarith
  have hgl : (T:ℝ) * -Real.log (1 - gam T) ≤ 1 := by
    have e : 1 - gam T = (T:ℝ) / (T + 1) := by unfold gam; field_simp; ring
    rw [e, Real.log_div hTpos.ne' (by positivity), neg_sub]
    have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < (T + 1) / T by positivity)
    rw [Real.log_div (by positivity) hTpos.ne'] at h1
    have : ((T:ℝ) + 1) / T - 1 = 1 / T := by field_simp; ring
    rw [this] at h1
    calc (T:ℝ) * (Real.log (T + 1) - Real.log T) ≤ T * (1 / T) :=
          mul_le_mul_of_nonneg_left h1 hTpos.le
      _ = 1 := by field_simp
  have h0 : likSum F D 0 = F.card := by simp [likSum, lik, pre_zero]
  have hT' : Real.log (lik fs D T) ≤ Real.log (likSum F D T) :=
    Real.log_le_log (hlikfs T) (Finset.single_le_sum (f := fun f => lik f D T)
      (fun f hf => lik_nonneg hF hnn hf D T) hfs)
  have hlogprod : Real.log (lik fs D T) = ∑ s : Fin T, Real.log (fs (D s).1 (D s).2) := by
    unfold lik; rw [pre_T, Real.log_prod (fun s _ => (hD s).ne')]
  calc ∑ t : Fin T, -Real.log (logPred F D t.val (D t).1 (D t).2)
      ≤ ∑ t : Fin T, (-Real.log (1 - gam T) +
          (Real.log (likSum F D t.val) - Real.log (likSum F D (t.val + 1)))) :=
        Finset.sum_le_sum fun t _ => hstep t
    _ = T * -Real.log (1 - gam T) + (Real.log (likSum F D 0) - Real.log (likSum F D T)) := by
        rw [Finset.sum_add_distrib, telescope T (fun k => Real.log (likSum F D k))]
        simp
    _ ≤ 1 + Real.log F.card + ∑ s : Fin T, -Real.log (fs (D s).1 (D s).2) := by
        rw [h0, Finset.sum_neg_distrib]
        linarith

end Log

section LogMeas

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

lemma lik_meas {T : ℕ} {f : X → Y → ℝ} (hf : Measurable (fun p : X × Y => f p.1 p.2)) (k : ℕ) :
    Measurable (fun D : Fin T → X × Y => lik f D k) := by
  unfold lik
  exact Finset.measurable_prod _ fun s _ => hf.comp (measurable_pi_apply s)

lemma likSum_meas {T : ℕ} {F : Finset (X → Y → ℝ)}
    (hjm : ∀ f ∈ F, Measurable (fun p : X × Y => f p.1 p.2)) (k : ℕ) :
    Measurable (fun D : Fin T → X × Y => likSum F D k) := by
  unfold likSum
  exact Finset.measurable_sum _ fun f hf => lik_meas (hjm f hf) k

lemma logPred_meas {T : ℕ} {F : Finset (X → Y → ℝ)}
    (hjm : ∀ f ∈ F, Measurable (fun p : X × Y => f p.1 p.2)) (k : ℕ) :
    Measurable (fun p : (Fin T → X × Y) × (X × Y) => logPred F p.1 k p.2.1 p.2.2) := by
  unfold logPred
  refine Finset.measurable_sum _ fun f hf => ?_
  have hpost : Measurable (fun D : Fin T → X × Y => post F f D k) := by
    unfold post
    exact Measurable.ite (measurableSet_lt measurable_const (likSum_meas hjm k))
      ((lik_meas (hjm f hf) k).div (likSum_meas hjm k)) measurable_const
  have hmix : Measurable (fun D : Fin T → X × Y => mixW F f D k) := by
    unfold mixW
    exact (hpost.const_mul _).add_const _
  exact (hmix.comp measurable_fst).mul ((hjm f hf).comp measurable_snd)

lemma logAlg_meas {T : ℕ} {F : Finset (X → Y → ℝ)}
    (hjm : ∀ f ∈ F, Measurable (fun p : X × Y => f p.1 p.2)) :
    Measurable (fun p : (Fin T → X × Y) × (X × Y) => logAlg F p.1 p.2.1 p.2.2) := by
  unfold logAlg
  exact (Finset.measurable_sum _ fun t _ => logPred_meas hjm t.val).const_mul _

theorem log_part (ν : Measure Y)
    (F : Finset (X → Y → ℝ)) (hF : F.Nonempty) (hdens : ∀ f ∈ F, IsCondDensity ν f)
    (T : ℕ) (hT : 0 < T) (M : Measure (X × Y)) [IsProbabilityMeasure M]
    (hpl : ∀ f ∈ F, Integrable (fun z : X × Y => max 0 (Real.log (f z.1 z.2))) M)
    (fs : X → Y → ℝ) (hfs : fs ∈ F) (hfpos : ∀ᵐ z ∂M, 0 < fs z.1 z.2)
    (hfint : Integrable (fun z : X × Y => logLoss (fs z.1) z.2) M) :
    (∀ D : Fin T → X × Y, (∀ᵐ z ∂M, 0 < logAlg F D z.1 z.2) ∧
        Integrable (fun z : X × Y => logLoss (logAlg F D z.1) z.2) M) ∧
    Integrable (fun D => popLoss M logLoss (logAlg F D)) (dataLaw M T) ∧
    ∫ D, popLoss M logLoss (logAlg F D) ∂(dataLaw M T) ≤
      popLoss M logLoss fs + (1 + Real.log F.card) / T := by
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have hnn : ∀ f ∈ F, ∀ x y, 0 ≤ f x y := fun f hf => (hdens f hf).1
  have hjm : ∀ f ∈ F, Measurable (fun p : X × Y => f p.1 p.2) := fun f hf => (hdens f hf).2.1
  set P : Measure (Fin T → X × Y) := Measure.pi fun _ => M with hPdef
  have hdl : dataLaw M T = P := rfl
  rw [hdl]
  set G : X × Y → ℝ := fun z => |Real.log (gam T / F.card)| + |Real.log (fs z.1 z.2)| +
    Real.log F.card + ∑ f ∈ F, max 0 (Real.log (f z.1 z.2)) with hGdef
  have hGi : Integrable G M := by
    have h1 : Integrable (fun z : X × Y => |Real.log (fs z.1 z.2)|) M := by
      have := hfint.abs
      simpa [logLoss, abs_neg] using this
    exact (((integrable_const _).add h1).add (integrable_const _)).add (integrable_finsetSum _ hpl)
  have hdomz : ∀ z : X × Y, 0 < fs z.1 z.2 → ∀ q, gam T / F.card * fs z.1 z.2 ≤ q →
      q ≤ ∑ f ∈ F, f z.1 z.2 → 0 < q ∧ ‖-Real.log q‖ ≤ G z := by
    intro z hz q h1 h2
    obtain ⟨hq, hb⟩ := log_dom hF hnn hT hfs z.1 z.2 hz q h1 h2
    exact ⟨hq, by rw [Real.norm_eq_abs, abs_neg]; exact hb⟩
  have hAm := logAlg_meas (T := T) hjm
  have hAD : ∀ D : Fin T → X × Y, (∀ᵐ z ∂M, 0 < logAlg F D z.1 z.2) ∧
      Integrable (fun z : X × Y => logLoss (logAlg F D z.1) z.2) M := by
    intro D
    have hmD : Measurable (fun z : X × Y => logAlg F D z.1 z.2) :=
      Measurable.comp (g := fun p : (Fin T → X × Y) × (X × Y) => logAlg F p.1 p.2.1 p.2.2)
        (f := Prod.mk D) hAm measurable_prodMk_left
    refine ⟨?_, ?_⟩
    · filter_upwards [hfpos] with z hz
      exact (hdomz z hz _ (logAlg_bounds hF hnn hT hfs D z.1 z.2).1
        (logAlg_bounds hF hnn hT hfs D z.1 z.2).2).1
    · refine Integrable.mono' hGi (Real.measurable_log.comp hmD).neg.aestronglyMeasurable ?_
      filter_upwards [hfpos] with z hz
      exact (hdomz z hz _ (logAlg_bounds hF hnn hT hfs D z.1 z.2).1
        (logAlg_bounds hF hnn hT hfs D z.1 z.2).2).2
  have hGp : Integrable (fun p : (Fin T → X × Y) × (X × Y) => G p.2) (P.prod M) := hGi.comp_snd P
  have hAi : Integrable (fun p : (Fin T → X × Y) × (X × Y) => -Real.log (logAlg F p.1 p.2.1 p.2.2))
      (P.prod M) := by
    refine Integrable.mono' hGp (Real.measurable_log.comp hAm).neg.aestronglyMeasurable ?_
    filter_upwards [ae_snd' (T := T) M hfpos] with p hp
    exact (hdomz p.2 hp _ (logAlg_bounds hF hnn hT hfs p.1 p.2.1 p.2.2).1
      (logAlg_bounds hF hnn hT hfs p.1 p.2.1 p.2.2).2).2
  have hpop : Integrable (fun D => popLoss M logLoss (logAlg F D)) P := hAi.integral_prod_left
  -- per-round losses
  let φ : Fin T → (Fin T → X × Y) → X × Y → ℝ := fun t D z => -Real.log (logPred F D t.val z.1 z.2)
  have hφm : ∀ t, Measurable (fun p : (Fin T → X × Y) × (X × Y) => φ t p.1 p.2) := fun t =>
    (Real.measurable_log.comp (logPred_meas hjm t.val)).neg
  have hφi : ∀ t, Integrable (fun p : (Fin T → X × Y) × (X × Y) => φ t p.1 p.2) (P.prod M) := by
    intro t
    refine Integrable.mono' hGp (hφm t).aestronglyMeasurable ?_
    filter_upwards [ae_snd' (T := T) M hfpos] with p hp
    exact (hdomz p.2 hp _ (logPred_bounds hF hnn hT hfs p.1 t.val p.2.1 p.2.2).1
      (logPred_bounds hF hnn hT hfs p.1 t.val p.2.1 p.2.2).2).2
  have hφz : ∀ t D, Integrable (fun z => φ t D z) M := by
    intro t D
    refine Integrable.mono' hGi (Measurable.comp
      (g := fun p : (Fin T → X × Y) × (X × Y) => φ t p.1 p.2) (f := Prod.mk D) (hφm t)
      measurable_prodMk_left).aestronglyMeasurable ?_
    filter_upwards [hfpos] with z hz
    exact (hdomz z hz _ (logPred_bounds hF hnn hT hfs D t.val z.1 z.2).1
      (logPred_bounds hF hnn hT hfs D t.val z.1 z.2).2).2
  have hdep : ∀ t D z, φ t (Function.update D t z) = φ t D := by
    intro t D z; funext z'; simp only [φ, logPred_update]
  have ho := fun t => o2b M t (φ t) (hφm t) (hφi t) (hdep t)
  -- comparator
  let ψ : Fin T → (Fin T → X × Y) → X × Y → ℝ := fun _ _ z => -Real.log (fs z.1 z.2)
  have hψm : ∀ t, Measurable (fun p : (Fin T → X × Y) × (X × Y) => ψ t p.1 p.2) := fun t =>
    (Real.measurable_log.comp ((hjm fs hfs).comp measurable_snd)).neg
  have hψi : ∀ t, Integrable (fun p : (Fin T → X × Y) × (X × Y) => ψ t p.1 p.2) (P.prod M) :=
    fun t => hfint.comp_snd P
  have hoψ := fun t => o2b M t (ψ t) (hψm t) (hψi t) (fun _ _ => rfl)
  have hψval : ∀ t, ∫ D, ψ t D (D t) ∂P = popLoss M logLoss fs := by
    intro t
    rw [(hoψ t).2]
    simp only [ψ, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rfl
  have hpt : ∀ D, popLoss M logLoss (logAlg F D) ≤ (1 / (T:ℝ)) * ∑ t, ∫ z, φ t D z ∂M := by
    intro D
    rw [← integral_finsetSum _ (fun t _ => hφz t D), ← integral_const_mul]
    refine integral_mono_ae (hAD D).2 ((integrable_finsetSum _ fun t _ => hφz t D).const_mul _) ?_
    filter_upwards [hfpos] with z hz
    have hq : ∀ t : Fin T, 0 < logPred F D t.val z.1 z.2 := fun t =>
      (hdomz z hz _ (logPred_bounds hF hnn hT hfs D t.val z.1 z.2).1
        (logPred_bounds hF hnn hT hfs D t.val z.1 z.2).2).1
    simp only [logLoss, φ]
    have hw : ∑ _t : Fin T, 1 / (T:ℝ) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    have hJ := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := Finset.univ)
      (w := fun _ : Fin T => 1 / (T:ℝ)) (p := fun t : Fin T => logPred F D t.val z.1 z.2)
      (fun _ _ => by positivity) hw (fun t _ => hq t)
    simp only [smul_eq_mul] at hJ
    have e1 : logAlg F D z.1 z.2 = ∑ t : Fin T, 1 / (T:ℝ) * logPred F D t.val z.1 z.2 := by
      unfold logAlg; rw [Finset.mul_sum]
    have e2 : 1 / (T:ℝ) * ∑ t : Fin T, -Real.log (logPred F D t.val z.1 z.2) =
        -∑ t : Fin T, 1 / (T:ℝ) * Real.log (logPred F D t.val z.1 z.2) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e1, e2]; linarith
  have hint1 : Integrable (fun D => (1 / (T:ℝ)) * ∑ t, ∫ z, φ t D z ∂M) P :=
    (integrable_finsetSum _ fun t _ => (hφi t).integral_prod_left).const_mul _
  have hreg : ∀ᵐ D ∂P, ∑ t, φ t D (D t) ≤ (1 + Real.log F.card) + ∑ t, ψ t D (D t) := by
    filter_upwards [ae_coords (T := T) M hfpos] with D hD
    exact log_regret hT hF hnn hfs D hD
  refine ⟨hAD, hpop, ?_⟩
  calc ∫ D, popLoss M logLoss (logAlg F D) ∂P
      ≤ ∫ D, (1 / (T:ℝ)) * ∑ t, ∫ z, φ t D z ∂M ∂P := integral_mono hpop hint1 hpt
    _ = (1 / (T:ℝ)) * ∫ D, ∑ t, φ t D (D t) ∂P := by
        rw [integral_const_mul, integral_finsetSum _ (fun t _ => (hφi t).integral_prod_left),
          integral_finsetSum _ (fun t _ => (ho t).1)]
        congr 1
        exact Finset.sum_congr rfl fun t _ => ((ho t).2).symm
    _ ≤ (1 / (T:ℝ)) * ∫ D, ((1 + Real.log F.card) + ∑ t, ψ t D (D t)) ∂P :=
        mul_le_mul_of_nonneg_left
          (integral_mono_ae (integrable_finsetSum _ (fun t _ => (ho t).1))
          ((integrable_const _).add (integrable_finsetSum _ (fun t _ => (hoψ t).1))) hreg)
          (by positivity)
    _ = popLoss M logLoss fs + (1 + Real.log F.card) / T := by
        rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun t _ => (hoψ t).1)),
          integral_finsetSum _ (fun t _ => (hoψ t).1), Finset.sum_congr rfl (fun t _ => hψval t)]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring

end LogMeas

end FoundationsRL.StatLearning.ImpAux

open FoundationsRL.StatLearning FoundationsRL.StatLearning.ImpAux in
theorem solution : ∃ C : ℝ, 0 < C ∧
    (∀ (X : Type u) [MeasurableSpace X] (F : Finset (X → ℝ)) (hF : F.Nonempty)
      (_hmeas : ∀ f ∈ F, Measurable f) (_hrange : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
      (T : ℕ) (_hT : 0 < T),
      ∃ A : (Fin T → X × ℝ) → X → ℝ,
        Measurable (fun p : (Fin T → X × ℝ) × X => A p.1 p.2) ∧
        (∀ D x, A D x ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ (M : Measure (X × ℝ)) [IsProbabilityMeasure M],
          (∀ᵐ z ∂M, z.2 ∈ Set.Icc (0 : ℝ) 1) →
          ∫ D, excessLoss M sqLoss F hF (A D) ∂(dataLaw M T) ≤
            C * Real.log (F.card : ℝ) / (T : ℝ)) ∧
    (∀ (X : Type u) (Y : Type v) [MeasurableSpace X] [MeasurableSpace Y]
      (ν : Measure Y) [SigmaFinite ν] (F : Finset (X → Y → ℝ)) (_hF : F.Nonempty)
      (_hdens : ∀ f ∈ F, IsCondDensity ν f)
      (T : ℕ) (_hT : 0 < T),
      ∃ A : (Fin T → X × Y) → X → Y → ℝ,
        Measurable (fun p : (Fin T → X × Y) × X × Y => A p.1 p.2.1 p.2.2) ∧
        (∀ D, IsCondDensity ν (A D)) ∧
        ∀ (M : Measure (X × Y)) [IsProbabilityMeasure M],
          (∀ f ∈ F, Integrable (fun z : X × Y => max 0 (Real.log (f z.1 z.2))) M) →
          ∀ fstar ∈ F, (∀ᵐ z ∂M, 0 < fstar z.1 z.2) →
            Integrable (fun z : X × Y => logLoss (fstar z.1) z.2) M →
            (∀ D, (∀ᵐ z ∂M, 0 < A D z.1 z.2) ∧
              Integrable (fun z : X × Y => logLoss (A D z.1) z.2) M) ∧
            Integrable (fun D => popLoss M logLoss (A D)) (dataLaw M T) ∧
            ∫ D, popLoss M logLoss (A D) ∂(dataLaw M T) ≤
              popLoss M logLoss fstar + C * Real.log (F.card : ℝ) / (T : ℝ)) := by
  refine ⟨3, by norm_num, ?_, ?_⟩
  · intro X _ F hF hmeas hrange T hT
    refine ⟨sqAlg F, sqAlg_meas hmeas, fun D x => sqAlg_mem hT hF hrange D x, ?_⟩
    intro M _ hy
    have h := sq_part F hF hmeas hrange T hT M hy
    have hlog : 0 ≤ Real.log (F.card : ℝ) := Real.log_nonneg (by exact_mod_cast hF.card_pos)
    have hTpos : (0:ℝ) < T := by exact_mod_cast hT
    calc _ ≤ 2 * Real.log F.card / T := h
      _ ≤ 3 * Real.log F.card / T := by gcongr; linarith
  · intro X Y _ _ ν _ F hF hdens T hT
    have hnn : ∀ f ∈ F, ∀ x y, 0 ≤ f x y := fun f hf => (hdens f hf).1
    have hjm : ∀ f ∈ F, Measurable (fun p : X × Y => f p.1 p.2) := fun f hf => (hdens f hf).2.1
    have hTpos : (0:ℝ) < T := by exact_mod_cast hT
    have hβ0 : ∀ D : Fin T → X × Y, ∀ f ∈ F, 0 ≤ betaW F f D := fun D f hf =>
      le_trans (by have := gam_pos T; positivity) (betaW_ge hF hnn f hf D hT)
    refine ⟨logAlg F, logAlg_meas hjm, fun D => ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x y
      rw [logAlg_eq]
      exact Finset.sum_nonneg fun f hf => mul_nonneg (hβ0 D f hf) (hnn f hf x y)
    · exact Measurable.comp (g := fun p : (Fin T → X × Y) × (X × Y) => logAlg F p.1 p.2.1 p.2.2)
        (f := Prod.mk D) (logAlg_meas hjm) measurable_prodMk_left
    · intro x
      simp_rw [logAlg_eq]
      have e : ∀ y, ENNReal.ofReal (∑ f ∈ F, betaW F f D * f x y) =
          ∑ f ∈ F, ENNReal.ofReal (betaW F f D) * ENNReal.ofReal (f x y) := by
        intro y
        rw [ENNReal.ofReal_sum_of_nonneg fun f hf => mul_nonneg (hβ0 D f hf) (hnn f hf x y)]
        exact Finset.sum_congr rfl fun f hf => ENNReal.ofReal_mul (hβ0 D f hf)
      simp_rw [e]
      have hmy : ∀ f ∈ F, Measurable (fun y => ENNReal.ofReal (f x y)) := fun f hf =>
        ENNReal.measurable_ofReal.comp ((hjm f hf).comp (measurable_prodMk_left (x := x)))
      rw [lintegral_finset_sum _ fun f hf => (hmy f hf).const_mul _]
      rw [Finset.sum_congr rfl fun f hf => by
        rw [lintegral_const_mul _ (hmy f hf), (hdens f hf).2.2 x, mul_one]]
      rw [← ENNReal.ofReal_sum_of_nonneg (hβ0 D), betaW_sum hF hnn D hT, ENNReal.ofReal_one]
    · intro M _ hpl fs hfs hfpos hfint
      obtain ⟨h1, h2, h3⟩ := log_part ν F hF hdens T hT M hpl fs hfs hfpos hfint
      refine ⟨h1, h2, ?_⟩
      rcases Nat.lt_or_ge 1 F.card with hc2 | hc1
      · have hl : (1:ℝ) ≤ 2 * Real.log F.card := by
          have hl2 : Real.log 2 ≤ Real.log F.card :=
            Real.log_le_log (by norm_num) (by exact_mod_cast hc2)
          have := Real.log_two_gt_d9
          linarith
        calc _ ≤ popLoss M logLoss fs + (1 + Real.log F.card) / T := h3
          _ ≤ popLoss M logLoss fs + 3 * Real.log F.card / T := by gcongr; linarith
      · have hc : F.card = 1 := le_antisymm hc1 hF.card_pos
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
        have hfa : fs = a := by rw [ha] at hfs; exact Finset.mem_singleton.1 hfs
        have hAeq : ∀ D : Fin T → X × Y, logAlg F D = fs := by
          intro D; funext x y
          rw [logAlg_eq]
          have hb := betaW_sum hF hnn D hT
          simp only [ha, Finset.sum_singleton] at hb ⊢
          rw [hb, one_mul, hfa]
        have : IsProbabilityMeasure (dataLaw M T) := by unfold dataLaw; infer_instance
        simp only [hAeq, integral_const, probReal_univ, smul_eq_mul, one_mul, hc, Nat.cast_one,
          Real.log_one, mul_zero, zero_div, add_zero, le_refl]
