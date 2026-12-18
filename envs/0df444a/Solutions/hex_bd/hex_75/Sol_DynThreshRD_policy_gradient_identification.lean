-- Prove2me | solution 1 for DynThreshRD.policy_gradient_identification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:24:50.359394+00:00
-- url     : https://prove2.me/submissions/a1cf6b29-574f-419e-9e5e-387f0bf2011f

import Definitions.hex_a1.hex_86.Def_DynThreshRD_Model
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace DynThreshRD.TH3
lemma liftHist_snoc (t : ℕ) (s : PHist t) (o : Obs) :
    IicProdIoc (X := fun _ => Obs) t (t+1) (liftHist t s, MeasurableEquiv.piSingleton (X := fun _ => Obs) t o)
      = liftHist (t+1) (Fin.snoc s o) := by
  funext i
  obtain ⟨i, hi⟩ := i
  have hi' := Finset.mem_Iic.mp hi
  simp only [IicProdIoc, liftHist]
  by_cases h : i ≤ t
  · simp only [h, ↓reduceDIte]
    by_cases h0 : i = 0
    · simp [h0]
    · simp only [h0, ↓reduceDIte]
      have : i - 1 < t := by omega
      simp [Fin.snoc, this]
  · simp only [h, ↓reduceDIte]
    have hit : i = t + 1 := by omega
    subst hit
    simp [Fin.snoc, MeasurableEquiv.piSingleton]
lemma dropDummy_liftHist (t : ℕ) (s : PHist t) : dropDummy t (liftHist t s) = s := by
  funext j; simp [dropDummy, liftHist]
lemma dropDummy_IicProdIoc (t : ℕ) (x : (i : Iic t) → Obs) (o : Obs) :
    dropDummy (t+1) (IicProdIoc (X := fun _ => Obs) t (t+1) (x, MeasurableEquiv.piSingleton (X := fun _ => Obs) t o))
      = Fin.snoc (dropDummy t x) o := by
  funext j
  obtain ⟨j, hj⟩ := j
  simp only [dropDummy, IicProdIoc]
  by_cases h : j + 1 ≤ t
  · simp only [h, ↓reduceDIte]
    have : j < t := by omega
    simp [Fin.snoc, this, dropDummy]
  · simp only [h, ↓reduceDIte]
    have : j = t := by omega
    subst this
    simp [Fin.snoc, MeasurableEquiv.piSingleton]
lemma measurable_liftHist (t : ℕ) : Measurable (liftHist t) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases h : i.1 = 0
  · simp only [liftHist, h, ↓reduceDIte]; exact measurable_const
  · simp only [liftHist, h, ↓reduceDIte]; exact measurable_pi_apply _
lemma measurable_snoc (t : ℕ) : Measurable (fun p : PHist t × Obs => (Fin.snoc p.1 p.2 : PHist (t+1))) := by
  refine measurable_pi_lambda _ (fun j => ?_)
  by_cases h : j.1 < t
  · simp only [Fin.snoc, h, ↓reduceDIte, cast_eq]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [Fin.snoc, h, ↓reduceDIte, cast_eq]
    exact measurable_snd
variable (M : Model)
lemma partialTraj_succ_apply (c : ℝ) (t : ℕ) (x : (i : Iic t) → Obs) :
    Kernel.partialTraj (X := fun _ => Obs) (trajKernel M c) t (t+1) x
      = (trajKernel M c t x).map (fun o => IicProdIoc (X := fun _ => Obs) t (t+1)
          (x, MeasurableEquiv.piSingleton (X := fun _ => Obs) t o)) := by
  rw [Kernel.partialTraj_succ_self]
  erw [Kernel.map_apply _ (measurable_IicProdIoc (X := fun _ => Obs))]
  rw [Kernel.prod_apply, Kernel.id_apply]
  erw [Kernel.map_apply _ (MeasurableEquiv.piSingleton (X := fun _ => Obs) t).measurable]
  rw [Measure.dirac_prod]
  erw [Measure.map_map (measurable_IicProdIoc (X := fun _ => Obs)) measurable_prodMk_left]
  erw [Measure.map_map ((measurable_IicProdIoc (X := fun _ => Obs)).comp measurable_prodMk_left)
    (MeasurableEquiv.piSingleton (X := fun _ => Obs) t).measurable]
  rfl
lemma law_eq (c : ℝ) (s : PHist 0) : law M c = contLaw M c 0 s := by
  unfold law contLaw Kernel.trajMeasure
  have h1 : (Measure.dirac (default : Obs)).map
      ((MeasurableEquiv.piUnique (fun i : Iic 0 => (fun _ : ℕ => Obs) i)).symm)
      = Measure.dirac ((MeasurableEquiv.piUnique (fun i : Iic 0 => (fun _ : ℕ => Obs) i)).symm default) :=
    Measure.map_dirac _
  rw [h1]
  rw [Measure.dirac_bind (Kernel.measurable _)]
  congr 1
  funext i
  obtain ⟨i, hi⟩ := i
  have : i = 0 := by simpa using hi
  subst this
  simp [liftHist]
lemma trajKernel_liftHist (c : ℝ) (t : ℕ) (s : PHist t) :
    trajKernel M c t (liftHist t s) = stepKernel M c t s := by
  simp [trajKernel, Kernel.comap_apply, dropDummy_liftHist]
lemma integral_contLaw_step (c : ℝ) (t : ℕ) (s : PHist t) (F : (ℕ → Obs) → ℝ)
    (hFm : StronglyMeasurable F) (hF : Integrable F (contLaw M c t s)) :
    ∫ ω, F ω ∂contLaw M c t s
      = ∫ o, (∫ ω, F ω ∂contLaw M c (t+1) (Fin.snoc s o)) ∂stepKernel M c t s := by
  unfold contLaw at hF ⊢
  have e := Kernel.traj_comp_partialTraj (X := fun _ => Obs) (κ := trajKernel M c) (show t ≤ t+1 by omega)
  rw [← e] at hF ⊢
  rw [Kernel.integral_comp hF, partialTraj_succ_apply]
  have hG : StronglyMeasurable (fun y : (i : Iic (t+1)) → Obs =>
      ∫ ω, F ω ∂(Kernel.traj (X := fun _ => Obs) (trajKernel M c) (t+1) y)) :=
    StronglyMeasurable.integral_kernel_prod_right' (κ := Kernel.traj (X := fun _ => Obs) (trajKernel M c) (t+1))
      (f := fun q => F q.2) (hFm.comp_measurable measurable_snd)
  rw [integral_map]
  · rw [trajKernel_liftHist]
    congr 1; funext o
    rw [liftHist_snoc]
  · exact ((measurable_IicProdIoc (X := fun _ => Obs)).comp
      (measurable_prodMk_left.comp (MeasurableEquiv.piSingleton (X := fun _ => Obs) t).measurable)).aemeasurable
  · exact hG.aestronglyMeasurable
lemma St_eq (ω : ℕ → Obs) (t : ℕ) : St ω t = dropDummy t (Preorder.frestrictLe t ω) := rfl
lemma law_eq_traj (c : ℝ) : law M c = Kernel.traj (X := fun _ => Obs) (trajKernel M c) 0
    (liftHist 0 Fin.elim0) := law_eq M c _
lemma integral_law_St (c : ℝ) (t : ℕ) (h : PHist t → ℝ) (hm : StronglyMeasurable h) :
    ∫ ω, h (St ω t) ∂law M c = ∫ y, h (dropDummy t y)
      ∂(Kernel.partialTraj (X := fun _ => Obs) (trajKernel M c) 0 t (liftHist 0 Fin.elim0)) := by
  rw [law_eq_traj, ← Kernel.traj_map_frestrictLe_apply, integral_map]
  · rfl
  · exact (Preorder.measurable_frestrictLe t).aemeasurable
  · exact (hm.comp_measurable (measurable_dropDummy t)).aestronglyMeasurable
lemma integral_law_succ (c : ℝ) (t : ℕ) (h : PHist (t+1) → ℝ) (hm : StronglyMeasurable h)
    (C : ℝ) (hb : ∀ x, |h x| ≤ C) :
    ∫ ω, h (St ω (t+1)) ∂law M c
      = ∫ ω, (∫ o, h (Fin.snoc (St ω t) o) ∂stepKernel M c t (St ω t)) ∂law M c := by
  have hG : StronglyMeasurable (fun s : PHist t => ∫ o, h (Fin.snoc s o) ∂stepKernel M c t s) :=
    StronglyMeasurable.integral_kernel_prod_right' (κ := stepKernel M c t)
      (f := fun q => h (Fin.snoc q.1 q.2)) (hm.comp_measurable (measurable_snoc t))
  rw [integral_law_St M c (t+1) h hm, integral_law_St M c t _ hG]
  have e := Kernel.partialTraj_comp_partialTraj (X := fun _ => Obs) (κ := trajKernel M c)
    (show 0 ≤ t by omega) (show t ≤ t+1 by omega)
  rw [← e]
  rw [Kernel.integral_comp]
  · congr 1; funext y
    rw [partialTraj_succ_apply, integral_map]
    · simp only [dropDummy_IicProdIoc]
      simp [trajKernel, Kernel.comap_apply]
    · exact ((measurable_IicProdIoc (X := fun _ => Obs)).comp
        (measurable_prodMk_left.comp (MeasurableEquiv.piSingleton (X := fun _ => Obs) t).measurable)).aemeasurable
    · exact (hm.comp_measurable (measurable_dropDummy _)).aestronglyMeasurable
  · refine Integrable.of_bound (C := C) (hm.comp_measurable (measurable_dropDummy _)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hb _)
def rOf : Resp → Obs → ℝ
  | .Y => fun o => o.2.2
  | .A => fun o => if o.2.1 then 1 else 0
lemma Resp_at_eq (R : Resp) (ω : ℕ → Obs) (t : ℕ) : R.at ω t = rOf R (ω (t+1)) := by
  cases R <;> rfl
lemma measurable_rOf (R : Resp) : Measurable (rOf R) := by
  cases R
  · exact measurable_snd.comp measurable_snd
  · have : rOf .A = (fun b : Bool => if b then (1:ℝ) else 0) ∘ (fun o : Obs => o.2.1) := rfl
    rw [this]
    exact (measurable_of_countable _).comp (measurable_fst.comp measurable_snd)
lemma measurable_Rat (R : Resp) (n : ℕ) : Measurable (fun ω : ℕ → Obs => R.at ω n) := by
  simp only [Resp_at_eq]
  exact (measurable_rOf R).comp (measurable_pi_apply _)
lemma measurable_retFrom (T : ℕ∞) (γ : ℝ) (R : Resp) (t : ℕ) : Measurable (retFrom T γ R t) := by
  unfold retFrom
  refine Measurable.tsum (fun j => ?_)
  split_ifs
  · exact (measurable_Rat R _).const_mul _
  · exact measurable_const
lemma measurable_absRetFrom (T : ℕ∞) (γ : ℝ) (R : Resp) (t : ℕ) :
    Measurable (absRetFrom T γ R t) := by
  unfold absRetFrom
  refine Measurable.ennreal_tsum (fun j => ?_)
  split_ifs
  · exact ((measurable_Rat R _).enorm).const_mul _
  · exact measurable_const
lemma enorm_retFrom_le (T : ℕ∞) {γ : ℝ} (hγ : 0 ≤ γ) (R : Resp) (t : ℕ) (ω : ℕ → Obs) :
    ‖retFrom T γ R t ω‖ₑ ≤ absRetFrom T γ R t ω := by
  unfold retFrom absRetFrom
  refine (enorm_tsum_le_tsum_enorm).trans (le_of_eq ?_)
  congr 1; funext j
  split_ifs
  · rw [enorm_mul, Real.enorm_of_nonneg (pow_nonneg hγ _)]
  · simp
lemma summable_of_tsum_enorm_ne_top {a : ℕ → ℝ} (h : ∑' j, ‖a j‖ₑ ≠ ⊤) : Summable a := by
  apply Summable.of_nnnorm
  exact ENNReal.tsum_coe_ne_top_iff_summable.mp h
lemma retFrom_eq_zero (T : ℕ∞) (γ : ℝ) (R : Resp) (t : ℕ) (ht : ¬ (t : ℕ∞) ≤ T) (ω : ℕ → Obs) :
    retFrom T γ R t ω = 0 := by
  unfold retFrom
  refine (tsum_congr (fun j => ?_)).trans tsum_zero
  have : ¬ ((t + j : ℕ) : ℕ∞) ≤ T := fun h => ht (le_trans (by exact_mod_cast Nat.le_add_right t j) h)
  rw [if_neg this]
lemma absRetFrom_eq_zero (T : ℕ∞) (γ : ℝ) (R : Resp) (t : ℕ) (ht : ¬ (t : ℕ∞) ≤ T) (ω : ℕ → Obs) :
    absRetFrom T γ R t ω = 0 := by
  unfold absRetFrom
  refine (tsum_congr (fun j => ?_)).trans tsum_zero
  have : ¬ ((t + j : ℕ) : ℕ∞) ≤ T := fun h => ht (le_trans (by exact_mod_cast Nat.le_add_right t j) h)
  rw [if_neg this]
lemma absRetFrom_succ (T : ℕ∞) {γ : ℝ} (hγ : 0 ≤ γ) (R : Resp) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (ω : ℕ → Obs) :
    absRetFrom T γ R t ω = ‖rOf R (ω (t+1))‖ₑ + ENNReal.ofReal γ * absRetFrom T γ R (t+1) ω := by
  unfold absRetFrom
  rw [tsum_eq_zero_add' ENNReal.summable, ← ENNReal.tsum_mul_left]
  have h0 : (if ((t + 0 : ℕ) : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ 0) * ‖R.at ω (t + 0)‖ₑ else 0)
      = ‖rOf R (ω (t+1))‖ₑ := by
    rw [Nat.add_zero, if_pos ht, pow_zero, ENNReal.ofReal_one, one_mul, Resp_at_eq]
  rw [h0]
  congr 1
  refine tsum_congr (fun j => ?_)
  have e : t + (j+1) = t + 1 + j := by omega
  rw [e]
  split_ifs
  · rw [pow_succ', ENNReal.ofReal_mul hγ, mul_assoc]
  · rw [mul_zero]
lemma retFrom_succ (T : ℕ∞) (γ : ℝ) (R : Resp) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (ω : ℕ → Obs) (hs : Summable (fun j : ℕ =>
      if ((t + 1 + j : ℕ) : ℕ∞) ≤ T then γ ^ j * R.at ω (t + 1 + j) else 0)) :
    retFrom T γ R t ω = rOf R (ω (t+1)) + γ * retFrom T γ R (t+1) ω := by
  set a : ℕ → ℝ := fun j => if ((t + j : ℕ) : ℕ∞) ≤ T then γ ^ j * R.at ω (t + j) else 0 with ha
  set b : ℕ → ℝ := fun j => if ((t + 1 + j : ℕ) : ℕ∞) ≤ T then γ ^ j * R.at ω (t + 1 + j) else 0
    with hb
  have hab : ∀ j, a (j+1) = γ * b j := by
    intro j
    simp only [ha, hb]
    rw [show t + (j+1) = t+1+j by omega]
    split_ifs <;> ring
  have h1 : retFrom T γ R t ω = ∑' j, a j := rfl
  have h2 : retFrom T γ R (t+1) ω = ∑' j, b j := rfl
  have hs' : Summable (fun j => a (j+1)) := by
    simp only [hab]; exact hs.mul_left γ
  rw [h1, h2, tsum_eq_zero_add' hs', ← tsum_mul_left]
  have h0 : a 0 = rOf R (ω (t+1)) := by
    simp only [ha]
    rw [Nat.add_zero, if_pos ht, pow_zero, one_mul, Resp_at_eq]
  rw [h0]
  simp only [hab]
lemma retFrom_succ' (T : ℕ∞) {γ : ℝ} (hγ : 0 ≤ γ) (R : Resp) (t : ℕ) (ht : (t : ℕ∞) ≤ T)
    (ω : ℕ → Obs) (hfin : absRetFrom T γ R (t+1) ω ≠ ⊤) :
    retFrom T γ R t ω = rOf R (ω (t+1)) + γ * retFrom T γ R (t+1) ω := by
  apply retFrom_succ T γ R t ht ω
  apply summable_of_tsum_enorm_ne_top
  refine ne_top_of_le_ne_top hfin (le_of_eq ?_)
  unfold absRetFrom
  congr 1; funext j
  split_ifs
  · rw [enorm_mul, Real.enorm_of_nonneg (pow_nonneg hγ _)]
  · simp
lemma retFrom_zero (T : ℕ∞) (γ : ℝ) (R : Resp) (ω : ℕ → Obs) :
    retFrom T γ R 0 ω = dsum T γ (fun t => R.at ω t) := by
  unfold retFrom dsum; simp
instance contLaw_prob (c : ℝ) (t : ℕ) (s : PHist t) : IsProbabilityMeasure (contLaw M c t s) := by
  unfold contLaw; infer_instance
lemma traj_prefix_ae (c : ℝ) (a : ℕ) (x : (i : Iic a) → Obs) :
    ∀ᵐ ω ∂(Kernel.traj (X := fun _ => Obs) (trajKernel M c) a x), Preorder.frestrictLe a ω = x := by
  have h := Kernel.traj_map_frestrictLe_apply (X := fun _ => Obs) (κ := trajKernel M c) a a x
  rw [Kernel.partialTraj_self, Kernel.id_apply] at h
  have hm : MeasurableSet {y : (i : Iic a) → Obs | y ≠ x} := (measurableSet_singleton x).compl
  rw [ae_iff]
  have h2 := congrArg (fun μ => μ {y | y ≠ x}) h
  rw [Measure.map_apply (Preorder.measurable_frestrictLe a) hm, Measure.dirac_apply' _ hm] at h2
  simpa using h2
lemma contLaw_last_ae (c : ℝ) (t : ℕ) (s : PHist t) (o : Obs) :
    ∀ᵐ ω ∂contLaw M c (t+1) (Fin.snoc s o), ω (t+1) = o := by
  filter_upwards [traj_prefix_ae M c (t+1) (liftHist (t+1) (Fin.snoc s o))] with ω hω
  have := congrFun hω ⟨t+1, by simp⟩
  simpa [Preorder.frestrictLe, liftHist, Fin.snoc] using this
lemma lintegral_contLaw_step (c : ℝ) (t : ℕ) (s : PHist t) (F : (ℕ → Obs) → ℝ≥0∞)
    (hFm : Measurable F) :
    ∫⁻ ω, F ω ∂contLaw M c t s
      = ∫⁻ o, (∫⁻ ω, F ω ∂contLaw M c (t+1) (Fin.snoc s o)) ∂stepKernel M c t s := by
  unfold contLaw
  have e := Kernel.traj_comp_partialTraj (X := fun _ => Obs) (κ := trajKernel M c) (show t ≤ t+1 by omega)
  rw [← e, Kernel.lintegral_comp _ _ _ hFm, partialTraj_succ_apply, lintegral_map]
  · rw [trajKernel_liftHist]
    congr 1; funext o
    rw [liftHist_snoc]
  · exact hFm.lintegral_kernel
  · exact (measurable_IicProdIoc (X := fun _ => Obs)).comp
      (measurable_prodMk_left.comp (MeasurableEquiv.piSingleton (X := fun _ => Obs) t).measurable)
variable (T : ℕ∞) (γ : ℝ) (R : Resp)
def BoundAt (B p : ℝ) : Prop :=
  ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ s : PHist t,
    ∫⁻ ω, absRetFrom T γ R t ω ∂contLaw M p t s ≤ ENNReal.ofReal B
def W (p : ℝ) (t : ℕ) (s : PHist t) : ℝ := ∫ ω, retFrom T γ R t ω ∂contLaw M p t s
variable {M T γ R}
lemma BoundAt.all {B p : ℝ} (h : BoundAt M T γ R B p) (t : ℕ) (s : PHist t) :
    ∫⁻ ω, absRetFrom T γ R t ω ∂contLaw M p t s ≤ ENNReal.ofReal B := by
  by_cases ht : (t : ℕ∞) ≤ T
  · exact h t ht s
  · simp [absRetFrom_eq_zero T γ R t ht]
lemma integrable_retFrom (hγ : 0 ≤ γ) {B p : ℝ} (h : BoundAt M T γ R B p) (t : ℕ) (s : PHist t) :
    Integrable (retFrom T γ R t) (contLaw M p t s) :=
  ⟨(measurable_retFrom T γ R t).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono (enorm_retFrom_le T hγ R t))
      (lt_of_le_of_lt (h.all t s) ENNReal.ofReal_lt_top)⟩
lemma abs_W_le (hγ : 0 ≤ γ) {B p : ℝ} (hB : 0 ≤ B) (h : BoundAt M T γ R B p) (t : ℕ) (s : PHist t) :
    |W M T γ R p t s| ≤ B := by
  have h1 := (enorm_integral_le_lintegral_enorm _).trans
    ((lintegral_mono (enorm_retFrom_le T hγ R t)).trans (h.all t s))
  unfold W
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hB] at h1
  exact h1
lemma measurable_W (p : ℝ) (t : ℕ) : StronglyMeasurable (W M T γ R p t) := by
  have := StronglyMeasurable.integral_kernel_prod_right'
    (κ := Kernel.traj (X := fun _ => Obs) (trajKernel M p) t)
    (f := fun q => retFrom T γ R t q.2)
    ((measurable_retFrom T γ R t).stronglyMeasurable.comp_measurable measurable_snd)
  exact this.comp_measurable (measurable_liftHist t)
lemma integral_retFrom_snoc (hγ : 0 ≤ γ) {B p : ℝ} (h : BoundAt M T γ R B p) (t : ℕ)
    (ht : (t : ℕ∞) ≤ T) (s : PHist t) (o : Obs) :
    ∫ ω, retFrom T γ R t ω ∂contLaw M p (t+1) (Fin.snoc s o)
      = rOf R o + γ * W M T γ R p (t+1) (Fin.snoc s o) := by
  have hfin : ∀ᵐ ω ∂contLaw M p (t+1) (Fin.snoc s o), absRetFrom T γ R (t+1) ω < ⊤ :=
    ae_lt_top (measurable_absRetFrom T γ R (t+1))
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.all (t+1) _))
  have hae : ∀ᵐ ω ∂contLaw M p (t+1) (Fin.snoc s o),
      retFrom T γ R t ω = rOf R o + γ * retFrom T γ R (t+1) ω := by
    filter_upwards [hfin, contLaw_last_ae M p t s o] with ω h1 h2
    rw [retFrom_succ' T hγ R t ht ω h1.ne, h2]
  rw [integral_congr_ae hae, integral_add (integrable_const _)
    ((integrable_retFrom hγ h (t+1) _).const_mul γ), integral_const, integral_const_mul]
  simp [W]
lemma lintegral_absRetFrom_snoc (hγ : 0 ≤ γ) (p : ℝ) (t : ℕ)
    (ht : (t : ℕ∞) ≤ T) (s : PHist t) (o : Obs) :
    ∫⁻ ω, absRetFrom T γ R t ω ∂contLaw M p (t+1) (Fin.snoc s o)
      = ‖rOf R o‖ₑ + ENNReal.ofReal γ * ∫⁻ ω, absRetFrom T γ R (t+1) ω ∂contLaw M p (t+1) (Fin.snoc s o) := by
  have hae : ∀ᵐ ω ∂contLaw M p (t+1) (Fin.snoc s o),
      absRetFrom T γ R t ω = ‖rOf R o‖ₑ + ENNReal.ofReal γ * absRetFrom T γ R (t+1) ω := by
    filter_upwards [contLaw_last_ae M p t s o] with ω h2
    rw [absRetFrom_succ T hγ R t ht ω, h2]
  rw [lintegral_congr_ae hae, lintegral_add_left measurable_const, lintegral_const,
    lintegral_const_mul _ (measurable_absRetFrom T γ R (t+1))]
  simp
lemma W_bellman (hγ : 0 ≤ γ) {B p : ℝ} (h : BoundAt M T γ R B p) (t : ℕ)
    (ht : (t : ℕ∞) ≤ T) (s : PHist t) :
    W M T γ R p t s = ∫ o, (rOf R o + γ * W M T γ R p (t+1) (Fin.snoc s o)) ∂stepKernel M p t s := by
  unfold W
  rw [integral_contLaw_step M p t s _ (measurable_retFrom T γ R t).stronglyMeasurable
    (integrable_retFrom hγ h t s)]
  congr 1; funext o
  exact integral_retFrom_snoc hγ h t ht s o
lemma lintegral_rOf_step_le (hγ : 0 ≤ γ) {B p : ℝ} (h : BoundAt M T γ R B p) (t : ℕ)
    (ht : (t : ℕ∞) ≤ T) (s : PHist t) :
    ∫⁻ o, ‖rOf R o‖ₑ ∂stepKernel M p t s ≤ ENNReal.ofReal B := by
  refine le_trans ?_ (h t ht s)
  rw [lintegral_contLaw_step M p t s _ (measurable_absRetFrom T γ R t)]
  refine lintegral_mono (fun o => ?_)
  rw [lintegral_absRetFrom_snoc hγ p t ht s o]
  exact le_self_add
variable (M) in
lemma lintegral_stepKernel (q : ℝ) (t : ℕ) (s : PHist t) (φ : Obs → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ o, φ o ∂stepKernel M q t s
      = ∫⁻ z, ∫⁻ y, φ (z, thr q z, y) ∂M.kY t (s, z, thr q z) ∂M.kZ t s := by
  have hm : Measurable (fun bc : EReal × ℝ => φ (bc.1, thr q bc.1, bc.2)) :=
    hφ.comp (measurable_obsOf q)
  rw [stepKernel, Kernel.map_apply _ (measurable_obsOf q), lintegral_map hφ (measurable_obsOf q),
    Kernel.lintegral_compProd _ _ _ hm]
  rfl
variable (M) in
lemma integral_stepKernel (q : ℝ) (t : ℕ) (s : PHist t) (φ : Obs → ℝ) (hφm : StronglyMeasurable φ)
    (hφ : Integrable φ (stepKernel M q t s)) :
    ∫ o, φ o ∂stepKernel M q t s
      = ∫ z, ∫ y, φ (z, thr q z, y) ∂M.kY t (s, z, thr q z) ∂M.kZ t s := by
  rw [stepKernel, Kernel.map_apply _ (measurable_obsOf q)] at hφ ⊢
  rw [integral_map (measurable_obsOf q).aemeasurable hφm.aestronglyMeasurable]
  have h2 : Integrable (fun x : EReal × ℝ => φ (x.1, thr q x.1, x.2)) ((M.kZ t ⊗ₖ kYat M q t) s) :=
    (integrable_map_measure hφm.aestronglyMeasurable (measurable_obsOf q).aemeasurable).mp hφ
  rw [ProbabilityTheory.integral_compProd h2]
  rfl
lemma measurable_snocAt (t : ℕ) (s : PHist t) : Measurable (fun o : Obs => (Fin.snoc s o : PHist (t+1))) :=
  (measurable_snoc t).comp (measurable_const.prodMk measurable_id)
lemma measurable_contLaw_y (p : ℝ) (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) :
    Measurable (fun y : ℝ => contLaw M p (t+1) (Fin.snoc s (z, a, y))) := by
  unfold contLaw
  exact (Kernel.measurable _).comp ((measurable_liftHist _).comp ((measurable_snocAt t s).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
variable (M) in
lemma lintegral_forcedLaw (p : ℝ) (t : ℕ) (s : PHist t) (z : EReal) (a : Bool)
    (F : (ℕ → Obs) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F ω ∂forcedLaw M p t s z a
      = ∫⁻ y, ∫⁻ ω, F ω ∂contLaw M p (t+1) (Fin.snoc s (z, a, y)) ∂M.kY t (s, z, a) := by
  unfold forcedLaw
  rw [Measure.lintegral_bind (measurable_contLaw_y p t s z a).aemeasurable hF.aemeasurable]
lemma measurable_snocMap (t : ℕ) : Measurable (fun q : (PHist t × EReal × Bool) × ℝ =>
    liftHist (t+1) (Fin.snoc q.1.1 (q.1.2.1, q.1.2.2, q.2))) :=
  (measurable_liftHist _).comp ((measurable_snoc t).comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd))))
variable (M) in
def forcedK (p : ℝ) (t : ℕ) : Kernel (PHist t × EReal × Bool) (ℕ → Obs) :=
  ((Kernel.traj (X := fun _ => Obs) (trajKernel M p) (t+1)).comap _ (measurable_snocMap t))
    ∘ₖ (Kernel.id ×ₖ M.kY t)
instance forcedK_markov (p : ℝ) (t : ℕ) : IsMarkovKernel (forcedK M p t) := by
  unfold forcedK; infer_instance
lemma forcedK_apply (p : ℝ) (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) :
    forcedK M p t (s, z, a) = forcedLaw M p t s z a := by
  ext A hA
  rw [forcedK, Kernel.comp_apply' _ _ _ hA, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    lintegral_map (Kernel.measurable_coe _ hA) measurable_prodMk_left, forcedLaw,
    Measure.bind_apply hA (measurable_contLaw_y p t s z a).aemeasurable]
  rfl
instance forcedLaw_prob (p : ℝ) (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) :
    IsProbabilityMeasure (forcedLaw M p t s z a) := by
  rw [← forcedK_apply]; infer_instance
variable (T γ R) in
lemma measurable_Q (p : ℝ) (t : ℕ) :
    StronglyMeasurable (fun q : PHist t × EReal × Bool => Q M T γ p R t q.1 q.2.1 q.2.2) := by
  have := StronglyMeasurable.integral_kernel_prod_right' (κ := forcedK M p t)
    (f := fun q => retFrom T γ R t q.2)
    ((measurable_retFrom T γ R t).stronglyMeasurable.comp_measurable measurable_snd)
  convert this using 1
  funext q
  rw [Q, ← forcedK_apply]
lemma lintegral_absRet_forced_le (hγ : 0 ≤ γ) {B p : ℝ} (h : BoundAt M T γ R B p) (t : ℕ)
    (ht : (t : ℕ∞) ≤ T) (s : PHist t) (z : EReal) (a : Bool) :
    ∫⁻ ω, absRetFrom T γ R t ω ∂forcedLaw M p t s z a
      ≤ ∫⁻ y, ‖rOf R (z, a, y)‖ₑ ∂M.kY t (s, z, a) + ENNReal.ofReal γ * ENNReal.ofReal B := by
  rw [lintegral_forcedLaw M p t s z a _ (measurable_absRetFrom T γ R t)]
  calc ∫⁻ y, ∫⁻ ω, absRetFrom T γ R t ω ∂contLaw M p (t+1) (Fin.snoc s (z, a, y)) ∂M.kY t (s, z, a)
      ≤ ∫⁻ y, (‖rOf R (z, a, y)‖ₑ + ENNReal.ofReal γ * ENNReal.ofReal B) ∂M.kY t (s, z, a) := by
        refine lintegral_mono (fun y => ?_)
        rw [lintegral_absRetFrom_snoc hγ p t ht s _]
        gcongr
        exact h.all _ _
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
lemma Q_formula (hγ : 0 ≤ γ) {B p : ℝ} (h : BoundAt M T γ R B p) (t : ℕ)
    (ht : (t : ℕ∞) ≤ T) (s : PHist t) (z : EReal) (a : Bool)
    (hr : ∫⁻ y, ‖rOf R (z, a, y)‖ₑ ∂M.kY t (s, z, a) ≠ ⊤) :
    Q M T γ p R t s z a
      = ∫ y, (rOf R (z, a, y) + γ * W M T γ R p (t+1) (Fin.snoc s (z, a, y))) ∂M.kY t (s, z, a) := by
  have hint : Integrable (retFrom T γ R t) (forcedK M p t (s, z, a)) := by
    rw [forcedK_apply]
    refine ⟨(measurable_retFrom T γ R t).aestronglyMeasurable,
      lt_of_le_of_lt (lintegral_mono (enorm_retFrom_le T hγ R t))
        (lt_of_le_of_lt (lintegral_absRet_forced_le hγ h t ht s z a) ?_)⟩
    exact ENNReal.add_lt_top.mpr ⟨hr.lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have hG := StronglyMeasurable.integral_kernel_prod_right'
    (κ := (Kernel.traj (X := fun _ => Obs) (trajKernel M p) (t+1)).comap _ (measurable_snocMap t))
    (f := fun q => retFrom T γ R t q.2)
    ((measurable_retFrom T γ R t).stronglyMeasurable.comp_measurable measurable_snd)
  rw [Q, ← forcedK_apply]
  rw [forcedK] at hint ⊢
  rw [Kernel.integral_comp hint, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    integral_map measurable_prodMk_left.aemeasurable hG.aestronglyMeasurable]
  congr 1; funext y
  rw [Kernel.comap_apply]
  exact integral_retFrom_snoc hγ h t ht s (z, a, y)
lemma integral_Q_thr (hγ : 0 ≤ γ) {B p : ℝ} (hB : 0 ≤ B) (h : BoundAt M T γ R B p) (t : ℕ)
    (ht : (t : ℕ∞) ≤ T) (s : PHist t) (q : ℝ)
    (hr : ∫⁻ o, ‖rOf R o‖ₑ ∂stepKernel M q t s ≠ ⊤) :
    ∫ z, Q M T γ p R t s z (thr q z) ∂M.kZ t s
      = ∫ o, (rOf R o + γ * W M T γ R p (t+1) (Fin.snoc s o)) ∂stepKernel M q t s := by
  have hφm : StronglyMeasurable (fun o => rOf R o + γ * W M T γ R p (t+1) (Fin.snoc s o)) :=
    (measurable_rOf R).stronglyMeasurable.add
      (((measurable_W p (t+1)).comp_measurable (measurable_snocAt t s)).const_mul γ)
  have hφi : Integrable (fun o => rOf R o + γ * W M T γ R p (t+1) (Fin.snoc s o))
      (stepKernel M q t s) := by
    refine Integrable.add ⟨(measurable_rOf R).aestronglyMeasurable, hr.lt_top⟩ ?_
    refine Integrable.of_bound (C := |γ| * B)
      (((measurable_W p (t+1)).comp_measurable (measurable_snocAt t s)).const_mul γ).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun o => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_W_le hγ hB h _ _) (abs_nonneg γ)
  rw [integral_stepKernel M q t s _ hφm hφi]
  apply integral_congr_ae
  have hmeas : Measurable (fun z : EReal => ∫⁻ y, ‖rOf R (z, thr q z, y)‖ₑ ∂M.kY t (s, z, thr q z)) := by
    have h1 : Measurable (fun p' : PHist t × EReal × Bool =>
        ∫⁻ y, ‖rOf R (p'.2.1, p'.2.2, y)‖ₑ ∂M.kY t p') :=
      Measurable.lintegral_kernel_prod_right' (κ := M.kY t)
        (f := fun q' => ‖rOf R (q'.1.2.1, q'.1.2.2, q'.2)‖ₑ)
        ((measurable_rOf R).enorm.comp (measurable_fst.snd.fst.prodMk
          (measurable_fst.snd.snd.prodMk measurable_snd)))
    exact h1.comp (measurable_const.prodMk (measurable_id.prodMk (measurable_thr q)))
  have hfin : ∀ᵐ z ∂M.kZ t s, ∫⁻ y, ‖rOf R (z, thr q z, y)‖ₑ ∂M.kY t (s, z, thr q z) < ⊤ := by
    refine ae_lt_top hmeas ?_
    rw [← lintegral_stepKernel M q t s _ (measurable_rOf R).enorm]
    exact hr
  filter_upwards [hfin] with z hz
  exact Q_formula hγ h t ht s z (thr q z) hz.ne
lemma W_eq_integral_Q (hγ : 0 ≤ γ) {B p : ℝ} (hB : 0 ≤ B) (h : BoundAt M T γ R B p) (t : ℕ)
    (ht : (t : ℕ∞) ≤ T) (s : PHist t) :
    W M T γ R p t s = ∫ z, Q M T γ p R t s z (thr p z) ∂M.kZ t s := by
  rw [W_bellman hγ h t ht s, integral_Q_thr hγ hB h t ht s p
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_rOf_step_le hγ h t ht s))]
variable (M T γ R) in
def strip (c c' : ℝ) (t : ℕ) (s : PHist t) : ℝ :=
  ∫ z, Q M T γ c R t s z (thr c' z) ∂M.kZ t s - ∫ z, Q M T γ c R t s z (thr c z) ∂M.kZ t s
lemma integrable_phi (hγ : 0 ≤ γ) {B p : ℝ} (hB : 0 ≤ B) (h : BoundAt M T γ R B p) (t : ℕ)
    (s : PHist t) (q : ℝ) (hr : ∫⁻ o, ‖rOf R o‖ₑ ∂stepKernel M q t s ≠ ⊤) :
    Integrable (fun o => rOf R o + γ * W M T γ R p (t+1) (Fin.snoc s o)) (stepKernel M q t s) := by
  refine Integrable.add ⟨(measurable_rOf R).aestronglyMeasurable, hr.lt_top⟩ ?_
  refine Integrable.of_bound (C := |γ| * B)
    (((measurable_W p (t+1)).comp_measurable (measurable_snocAt t s)).const_mul γ).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun o => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_W_le hγ hB h _ _) (abs_nonneg γ)
lemma integrable_bdd_step (q : ℝ) (t : ℕ) (s : PHist t) (g : PHist (t+1) → ℝ)
    (hg : StronglyMeasurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    Integrable (fun o => g (Fin.snoc s o)) (stepKernel M q t s) :=
  Integrable.of_bound (C := C) (hg.comp_measurable (measurable_snocAt t s)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun o => by rw [Real.norm_eq_abs]; exact hC _))
lemma dW_identity (hγ : 0 ≤ γ) {B c c' : ℝ} (hB : 0 ≤ B) (hc : BoundAt M T γ R B c)
    (hc' : BoundAt M T γ R B c') (t : ℕ) (ht : (t : ℕ∞) ≤ T) (s : PHist t) :
    W M T γ R c' t s - W M T γ R c t s
      = γ * ∫ o, (W M T γ R c' (t+1) (Fin.snoc s o) - W M T γ R c (t+1) (Fin.snoc s o))
          ∂stepKernel M c' t s + strip M T γ R c c' t s := by
  have hr' : ∫⁻ o, ‖rOf R o‖ₑ ∂stepKernel M c' t s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_rOf_step_le hγ hc' t ht s)
  have e1 := W_bellman hγ hc' t ht s
  have e2 := integral_Q_thr hγ hB hc t ht s c' hr'
  have e3 := W_eq_integral_Q hγ hB hc t ht s
  unfold strip
  rw [e1, e3, e2]
  have i1 := integrable_phi hγ hB hc' t s c' hr'
  have i2 := integrable_phi hγ hB hc t s c' hr'
  have : ∫ o, (rOf R o + γ * W M T γ R c' (t+1) (Fin.snoc s o)) ∂stepKernel M c' t s
      - ∫ o, (rOf R o + γ * W M T γ R c (t+1) (Fin.snoc s o)) ∂stepKernel M c' t s
      = γ * ∫ o, (W M T γ R c' (t+1) (Fin.snoc s o) - W M T γ R c (t+1) (Fin.snoc s o))
          ∂stepKernel M c' t s := by
    rw [← integral_sub i1 i2, ← integral_const_mul]
    congr 1; funext o; ring
  linarith
lemma W_eq_zero (p : ℝ) (t : ℕ) (ht : ¬ (t : ℕ∞) ≤ T) (s : PHist t) : W M T γ R p t s = 0 := by
  unfold W
  simp [retFrom_eq_zero T γ R t ht]
variable (T) in
lemma summable_disc {γ : ℝ} (hγ : DiscountOK T γ) (K : ℝ) :
    Summable (fun t : ℕ => if (t : ℕ∞) ≤ T then γ ^ t * K else 0) := by
  induction T using ENat.recTopCoe with
  | top =>
    simp only [le_top, ↓reduceIte]
    exact (summable_geometric_of_lt_one hγ.1.le (hγ.2.2 rfl)).mul_right K
  | coe n =>
    apply summable_of_ne_finset_zero (s := Finset.range (n+1))
    intro t ht
    have : ¬ ((t : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
      rw [Nat.cast_le]; simp at ht; omega
    simp [this]
lemma value_eq_W (p : ℝ) : value M T γ R p = W M T γ R p 0 Fin.elim0 := by
  unfold value W
  rw [law_eq M p Fin.elim0]
  congr 1; funext ω
  rw [retFrom_zero]
lemma pdl (hγ : DiscountOK T γ) {B c c' : ℝ} (hB : 0 ≤ B) (hc : BoundAt M T γ R B c)
    (hc' : BoundAt M T γ R B c') :
    value M T γ R c' - value M T γ R c
      = ∑' t : ℕ, if (t : ℕ∞) ≤ T then
          γ ^ t * ∫ ω, strip M T γ R c c' t (St ω t) ∂law M c' else 0 := by
  have hγ0 : 0 ≤ γ := hγ.1.le
  set dW : (t : ℕ) → PHist t → ℝ := fun t s => W M T γ R c' t s - W M T γ R c t s with hdW
  have dW_bd : ∀ t s, |dW t s| ≤ 2 * B := by
    intro t s
    have := abs_W_le hγ0 hB hc' t s
    have := abs_W_le hγ0 hB hc t s
    simp only [hdW]
    rw [abs_le] at *; constructor <;> linarith
  have dW_meas : ∀ t, StronglyMeasurable (dW t) := fun t =>
    (measurable_W c' t).sub (measurable_W c t)
  set D : ℕ → ℝ := fun t => ∫ ω, dW t (St ω t) ∂law M c' with hD
  set a : ℕ → ℝ := fun t => if (t : ℕ∞) ≤ T then
    ∫ ω, strip M T γ R c c' t (St ω t) ∂law M c' else 0 with ha
  have D_bd : ∀ t, |D t| ≤ 2 * B := by
    intro t
    simp only [hD]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 2 * B) (Filter.Eventually.of_forall
      (fun ω => ?_))).trans (by simp)
    rw [Real.norm_eq_abs]; exact dW_bd _ _
  have hrec : ∀ t, D t = a t + γ * D (t+1) := by
    intro t
    by_cases ht : (t : ℕ∞) ≤ T
    · simp only [ha, ht, ↓reduceIte, hD]
      set ψ : PHist t → ℝ := fun s => ∫ o, dW (t+1) (Fin.snoc s o) ∂stepKernel M c' t s with hψ
      have hψm : StronglyMeasurable ψ :=
        StronglyMeasurable.integral_kernel_prod_right' (κ := stepKernel M c' t)
          (f := fun q => dW (t+1) (Fin.snoc q.1 q.2)) ((dW_meas (t+1)).comp_measurable (measurable_snoc t))
      have hψb : ∀ s, |ψ s| ≤ 2 * B := by
        intro s
        simp only [hψ]
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C := 2 * B) (Filter.Eventually.of_forall
          (fun o => ?_))).trans (by simp)
        rw [Real.norm_eq_abs]; exact dW_bd _ _
      have hstrip : ∀ s, strip M T γ R c c' t s = dW t s - γ * ψ s := by
        intro s
        have := dW_identity hγ0 hB hc hc' t ht s
        simp only [hdW, hψ]
        linarith
      have i1 : Integrable (fun ω => dW t (St ω t)) (law M c') :=
        Integrable.of_bound (C := 2 * B) ((dW_meas t).comp_measurable
          (measurable_pi_lambda _ (fun j => measurable_pi_apply _))).aestronglyMeasurable
          (Filter.Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact dW_bd _ _))
      have i2 : Integrable (fun ω => ψ (St ω t)) (law M c') :=
        Integrable.of_bound (C := 2 * B) (hψm.comp_measurable
          (measurable_pi_lambda _ (fun j => measurable_pi_apply _))).aestronglyMeasurable
          (Filter.Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hψb _))
      have hsucc : ∫ ω, ψ (St ω t) ∂law M c' = ∫ ω, dW (t+1) (St ω (t+1)) ∂law M c' :=
        (integral_law_succ M c' t (dW (t+1)) (dW_meas (t+1)) (2 * B) (dW_bd (t+1))).symm
      simp only [hstrip]
      rw [integral_sub i1 (i2.const_mul γ), integral_const_mul, hsucc]
      ring
    · have h1 : ∀ s, dW t s = 0 := fun s => by simp [hdW, W_eq_zero _ t ht]
      have ht' : ¬ ((t+1 : ℕ) : ℕ∞) ≤ T := fun h => ht (le_trans (by exact_mod_cast Nat.le_succ t) h)
      have h2 : ∀ s, dW (t+1) s = 0 := fun s => by simp [hdW, W_eq_zero _ (t+1) ht']
      simp [hD, ha, ht, h1, h2]
  have hpart : ∀ N, D 0 = (∑ t ∈ Finset.range N, γ ^ t * a t) + γ ^ N * D N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [ih, Finset.sum_range_succ, hrec N]; ring
  have hsum : Summable (fun t => γ ^ t * a t) := by
    refine Summable.of_norm_bounded (summable_disc T hγ (4 * B)) (fun t => ?_)
    simp only [ha]
    by_cases ht : (t : ℕ∞) ≤ T
    · simp only [ht, ↓reduceIte]
      rw [norm_mul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hγ0]
      gcongr
      have := hrec t
      simp only [ha, ht, ↓reduceIte] at this
      have h1 := D_bd t
      have h2 := D_bd (t+1)
      have hγ1 := hγ.2.1
      rw [Real.norm_eq_abs, abs_le]
      rw [abs_le] at h1 h2
      constructor <;> nlinarith
    · simp [ht]
  have hrem : Tendsto (fun N => γ ^ N * D N) atTop (𝓝 0) := by
    have h0 := (summable_disc T hγ (2 * B)).tendsto_atTop_zero
    refine squeeze_zero_norm (fun N => ?_) h0
    by_cases hN : (N : ℕ∞) ≤ T
    · simp only [hN, ↓reduceIte]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_nonneg hγ0]
      exact mul_le_mul_of_nonneg_left (D_bd N) (pow_nonneg hγ0 _)
    · have h2 : ∀ s, dW N s = 0 := fun s => by simp [hdW, W_eq_zero _ N hN]
      simp [hD, h2, hN]
  have hlim : Tendsto (fun N => ∑ t ∈ Finset.range N, γ ^ t * a t) atTop (𝓝 (D 0)) := by
    have : (fun N => ∑ t ∈ Finset.range N, γ ^ t * a t) = fun N => D 0 - γ ^ N * D N := by
      funext N; rw [hpart N]; ring
    rw [this]
    simpa using (tendsto_const_nhds (x := D 0)).sub hrem
  have hD0 : D 0 = value M T γ R c' - value M T γ R c := by
    rw [value_eq_W, value_eq_W]
    simp only [hD, hdW]
    have : ∀ ω : ℕ → Obs, St ω 0 = Fin.elim0 := fun ω => funext (fun j => j.elim0)
    simp only [this]
    simp
  rw [← hD0, ← tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim]
  refine tsum_congr (fun t => ?_)
  simp only [ha]
  split_ifs <;> simp
lemma measurable_coeR : Measurable (fun x : ℝ => (x : EReal)) := EReal.measurableEmbedding_coe.measurable
lemma measurableSet_image_coe {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet ((fun x : ℝ => (x : EReal)) '' I) :=
  EReal.measurableEmbedding_coe.measurableSet_image.mpr hI
lemma lintegral_image_coe_le (ν : Measure EReal) [IsFiniteMeasure ν] (f : ℝ → ℝ)
    (hdens : ∀ I : Set ℝ, MeasurableSet I →
      ν ((fun x : ℝ => (x : EReal)) '' I) = ∫⁻ x in I, ENNReal.ofReal (f x))
    (G : EReal → ℝ≥0∞) (hG : Measurable G) (I : Set ℝ) (hI : MeasurableSet I) :
    ∫⁻ z in (fun x : ℝ => (x : EReal)) '' I, G z ∂ν ≤ ∫⁻ x in I, G x * ENNReal.ofReal (f x) := by
  obtain ⟨F', hF'm, hF'le, hF'eq⟩ :=
    exists_measurable_le_lintegral_eq (volume : Measure ℝ) (fun x => ENNReal.ofReal (f x))
  have htot : ∫⁻ x, ENNReal.ofReal (f x) < ⊤ := by
    rw [← setLIntegral_univ, ← hdens Set.univ MeasurableSet.univ]; exact measure_lt_top _ _
  have hset : ∀ A : Set ℝ, MeasurableSet A → ∫⁻ x in A, F' x = ∫⁻ x in A, ENNReal.ofReal (f x) := by
    intro A hA
    have h1 : ∫⁻ x in A, F' x ≤ ∫⁻ x in A, ENNReal.ofReal (f x) := lintegral_mono (fun x => hF'le x)
    have h2 : ∫⁻ x in Aᶜ, F' x ≤ ∫⁻ x in Aᶜ, ENNReal.ofReal (f x) := lintegral_mono (fun x => hF'le x)
    have h3 := lintegral_add_compl (μ := volume) (fun x => F' x) hA
    have h4 := lintegral_add_compl (μ := volume) (fun x => ENNReal.ofReal (f x)) hA
    by_contra hne
    have hlt := lt_of_le_of_ne h1 hne
    have hb : ∫⁻ x in Aᶜ, F' x ≠ ⊤ := by
      refine ne_top_of_le_ne_top htot.ne ?_
      exact le_trans h2 (setLIntegral_le_lintegral _ _)
    have := ENNReal.add_lt_add_of_lt_of_le hb hlt h2
    rw [h3, h4, ← hF'eq] at this
    exact lt_irrefl _ this
  have hmeas : ν.restrict ((fun x : ℝ => (x : EReal)) '' I)
      = ((volume.restrict I).withDensity F').map (fun x : ℝ => (x : EReal)) := by
    ext A hA
    rw [Measure.restrict_apply hA, Measure.map_apply measurable_coeR hA,
      withDensity_apply _ (measurable_coeR hA), Measure.restrict_restrict (measurable_coeR hA),
      hset _ ((measurable_coeR hA).inter hI), ← hdens _ ((measurable_coeR hA).inter hI)]
    congr 1
    rw [Set.inter_comm _ I, Set.image_inter_preimage, Set.inter_comm]
  rw [hmeas, lintegral_map hG measurable_coeR,
    lintegral_withDensity_eq_lintegral_mul _ hF'm (g := fun a : ℝ => G a) (hG.comp measurable_coeR)]
  refine lintegral_mono (fun x => ?_)
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [mul_comm]
  exact mul_le_mul_right (hF'le x) _
lemma thr_ne_iff (c c' : ℝ) (z : EReal) :
    thr c' z ≠ thr c z ↔ z ∈ (fun x : ℝ => (x : EReal)) '' Set.Ico (min c c') (max c c') := by
  induction z using EReal.rec with
  | bot => simp [thr]
  | top => simp [thr]
  | coe x =>
    simp only [thr, EReal.coe_le_coe_iff, Set.mem_image, EReal.coe_eq_coe_iff, exists_eq_right,
      Set.mem_Ico, min_le_iff, lt_max_iff, ne_eq, decide_eq_decide]
    constructor
    · intro h
      by_cases h1 : c' ≤ x <;> by_cases h2 : c ≤ x
      · exact absurd ⟨fun _ => h2, fun _ => h1⟩ h
      · exact ⟨Or.inr h1, Or.inl (not_le.mp h2)⟩
      · exact ⟨Or.inl h2, Or.inr (not_le.mp h1)⟩
      · exact absurd ⟨fun h' => absurd h' h1, fun h' => absurd h' h2⟩ h
    · rintro ⟨h1, h2⟩ h
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · linarith
      · have := h.mpr h1; linarith
      · have := h.mp h1; linarith
      · linarith
lemma thr_switch (c c' : ℝ) (q : EReal → Bool → ℝ) (z : EReal) :
    q z (thr c' z) - q z (thr c z)
      = ((fun x : ℝ => (x : EReal)) '' Set.Ico (min c c') (max c c')).indicator
          (fun z => (if c' < c then 1 else -1) * (q z true - q z false)) z := by
  by_cases hz : z ∈ (fun x : ℝ => (x : EReal)) '' Set.Ico (min c c') (max c c')
  · rw [Set.indicator_of_mem hz]
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := hz
    by_cases hcc : c' < c
    · rw [min_eq_right hcc.le] at hx1; rw [max_eq_left hcc.le] at hx2
      have e1 : thr c' (x : EReal) = true := by simp [thr, hx1]
      have e2 : thr c (x : EReal) = false := by simp [thr, hx2]
      simp [e1, e2, hcc]
    · push Not at hcc
      rw [min_eq_left hcc] at hx1; rw [max_eq_right hcc] at hx2
      have e1 : thr c' (x : EReal) = false := by simp [thr, hx2]
      have e2 : thr c (x : EReal) = true := by simp [thr, hx1]
      simp [e1, e2, not_lt.mpr hcc]
  · rw [Set.indicator_of_notMem hz]
    have : thr c' z = thr c z := by
      by_contra hne; exact hz ((thr_ne_iff c c' z).mp hne)
    rw [this, sub_self]
lemma Ico_minmax_dist {c c' x : ℝ} (hx : x ∈ Set.Ico (min c c') (max c c')) : |x - c| ≤ |c' - c| := by
  obtain ⟨h1, h2⟩ := hx
  rcases le_total c c' with h | h
  · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
lemma volume_Ico_minmax (c c' : ℝ) :
    (volume (Set.Ico (min c c') (max c c'))) = ENNReal.ofReal |c' - c| := by
  rw [Real.volume_Ico, max_sub_min_eq_abs, abs_sub_comm]
lemma diffquot (ν : Measure EReal) [IsFiniteMeasure ν] (f : ℝ → ℝ)
    (hdens : ∀ I : Set ℝ, MeasurableSet I →
      ν ((fun x : ℝ => (x : EReal)) '' I) = ∫⁻ x in I, ENNReal.ofReal (f x))
    (hf0 : ∀ x, 0 ≤ f x) (J : EReal → ℝ) (hJ : Measurable J) (c : ℝ) (hfc : ContinuousAt f c)
    (hJc : ContinuousAt (fun x : ℝ => J x) c) :
    Tendsto (fun c' => |c' - c|⁻¹ *
        ∫ z in (fun x : ℝ => (x : EReal)) '' Set.Ico (min c c') (max c c'), J z ∂ν)
      (𝓝[≠] c) (𝓝 (J c * f c)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set K : ℝ := |J c| + |f c| + 1 with hK
  have hKpos : 0 < K := by positivity
  set ε1 : ℝ := min 1 (ε / (2 * K)) with hε1
  have hε1pos : 0 < ε1 := lt_min one_pos (by positivity)
  have hε1le : ε1 ≤ 1 := min_le_left _ _
  have hε1K : ε1 * K ≤ ε / 2 := by
    have : ε1 ≤ ε / (2 * K) := min_le_right _ _
    calc ε1 * K ≤ ε / (2 * K) * K := mul_le_mul_of_nonneg_right this hKpos.le
      _ = ε / 2 := by field_simp
  obtain ⟨δ1, hδ1, hf1⟩ := Metric.continuousAt_iff.mp hfc ε1 hε1pos
  obtain ⟨δ2, hδ2, hJ1⟩ := Metric.continuousAt_iff.mp hJc ε1 hε1pos
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun c' hc'ne hdist => ?_⟩
  have hne : c' ≠ c := hc'ne
  set L : ℝ := |c' - c| with hL
  have hLpos : 0 < L := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hLδ : L < min δ1 δ2 := by rw [hL, ← Real.dist_eq]; exact hdist
  set I : Set ℝ := Set.Ico (min c c') (max c c') with hI
  have hImeas : MeasurableSet I := measurableSet_Ico
  have hxI : ∀ x ∈ I, |f x - f c| < ε1 ∧ |J x - J c| < ε1 := by
    intro x hx
    have h1 : dist x c < min δ1 δ2 := by
      rw [Real.dist_eq]; exact lt_of_le_of_lt (Ico_minmax_dist hx) hLδ
    have h2 := hf1 (lt_of_lt_of_le h1 (min_le_left _ _))
    have h3 := hJ1 (lt_of_lt_of_le h1 (min_le_right _ _))
    rw [Real.dist_eq] at h2 h3
    exact ⟨h2, h3⟩
  set S : Set EReal := (fun x : ℝ => (x : EReal)) '' I with hS
  have hSmeas : MeasurableSet S := measurableSet_image_coe hImeas
  set m : ℝ := ν.real S with hm
  have hνS := hdens I hImeas
  have hνfin : ν S ≠ ⊤ := measure_ne_top ν S
  have hm_hi : m ≤ (f c + ε1) * L := by
    have h1 : ν S ≤ ENNReal.ofReal (f c + ε1) * ENNReal.ofReal L := by
      rw [hνS, ← volume_Ico_minmax, ← setLIntegral_const]
      refine lintegral_mono_ae ((ae_restrict_iff' hImeas).mpr (Filter.Eventually.of_forall
        (fun x hx => ENNReal.ofReal_le_ofReal ?_)))
      have := (hxI x hx).1; rw [abs_lt] at this; linarith
    have h2 : 0 ≤ f c + ε1 := by have := hf0 c; linarith
    rw [← ENNReal.ofReal_mul h2] at h1
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg h2 hLpos.le) h1
  have hm_lo : (f c - ε1) * L ≤ m := by
    have h1 : ENNReal.ofReal (f c - ε1) * ENNReal.ofReal L ≤ ν S := by
      rw [hνS, ← volume_Ico_minmax, ← setLIntegral_const]
      refine lintegral_mono_ae ((ae_restrict_iff' hImeas).mpr (Filter.Eventually.of_forall
        (fun x hx => ENNReal.ofReal_le_ofReal ?_)))
      have := (hxI x hx).1; rw [abs_lt] at this; linarith
    rw [← ENNReal.ofReal_mul' hLpos.le] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal hνfin).mp h1
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hint : IntegrableOn J S ν := by
    refine Integrable.of_bound (C := |J c| + ε1) hJ.aestronglyMeasurable ?_
    refine (ae_restrict_iff' hSmeas).mpr (Filter.Eventually.of_forall (fun z hz => ?_))
    obtain ⟨x, hx, rfl⟩ := hz
    have := (hxI x hx).2
    rw [Real.norm_eq_abs]
    have h3 := abs_sub_abs_le_abs_sub (J x) (J c)
    linarith
  have hE : ‖∫ z in S, (J z - J c) ∂ν‖ ≤ ε1 * m := by
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun z hz => ?_)
    obtain ⟨x, hx, rfl⟩ := hz
    rw [Real.norm_eq_abs]; exact (hxI x hx).2.le
  have hsplit : ∫ z in S, J z ∂ν = ∫ z in S, (J z - J c) ∂ν + J c * m := by
    rw [integral_sub hint (integrable_const _), setIntegral_const, smul_eq_mul, hm]; ring
  rw [Real.dist_eq, hsplit]
  set E := ∫ z in S, (J z - J c) ∂ν with hEdef
  rw [Real.norm_eq_abs] at hE
  set u := L⁻¹ * E with hu
  set v := L⁻¹ * m with hv
  have huL : u * L = E := by rw [hu]; field_simp
  have hvL : v * L = m := by rw [hv]; field_simp
  have hu_bd : |u| ≤ ε1 * (f c + ε1) := by
    have h1 : |u| * L ≤ ε1 * (f c + ε1) * L := by
      rw [← abs_of_pos hLpos, ← abs_mul, huL, abs_of_pos hLpos]
      calc |E| ≤ ε1 * m := hE
        _ ≤ ε1 * ((f c + ε1) * L) := mul_le_mul_of_nonneg_left hm_hi hε1pos.le
        _ = ε1 * (f c + ε1) * L := by ring
    exact le_of_mul_le_mul_right h1 hLpos
  have hv_bd : |v - f c| ≤ ε1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hexp : L⁻¹ * (E + J c * m) - J c * f c = u + J c * (v - f c) := by
    rw [hu, hv]; ring
  rw [hexp]
  have hfc0 := hf0 c
  calc |u + J c * (v - f c)| ≤ |u| + |J c| * |v - f c| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ ε1 * (f c + ε1) + |J c| * ε1 := by gcongr
    _ ≤ ε1 * K := by
        rw [hK, abs_of_nonneg hfc0]; nlinarith [abs_nonneg (J c)]
    _ < ε := by linarith
variable (M) in
lemma lintegral_contLaw_forced (p : ℝ) (t : ℕ) (s : PHist t) (F : (ℕ → Obs) → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ ω, F ω ∂contLaw M p t s = ∫⁻ z, ∫⁻ ω, F ω ∂forcedLaw M p t s z (thr p z) ∂M.kZ t s := by
  have hφ : Measurable (fun o : Obs => ∫⁻ ω, F ω ∂contLaw M p (t+1) (Fin.snoc s o)) := by
    unfold contLaw
    exact (hF.lintegral_kernel).comp ((measurable_liftHist _).comp (measurable_snocAt t s))
  rw [lintegral_contLaw_step M p t s F hF, lintegral_stepKernel M p t s _ hφ]
  congr 1; funext z
  rw [lintegral_forcedLaw M p t s z (thr p z) F hF]
lemma measurable_Q_at (p : ℝ) (t : ℕ) (s : PHist t) (a : Bool) :
    Measurable (fun z : EReal => Q M T γ p R t s z a) := by
  have hg : Measurable (fun z : EReal => ((s, z, a) : PHist t × EReal × Bool)) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have h2 := (measurable_Q (M := M) T γ R p t).measurable.comp hg
  exact h2
lemma measurable_Q_thr (p q : ℝ) (t : ℕ) (s : PHist t) :
    Measurable (fun z : EReal => Q M T γ p R t s z (thr q z)) := by
  have hg : Measurable (fun z : EReal => ((s, z, thr q z) : PHist t × EReal × Bool)) :=
    measurable_const.prodMk (measurable_id.prodMk (measurable_thr q))
  have h2 := (measurable_Q (M := M) T γ R p t).measurable.comp hg
  exact h2
lemma integrable_Q_thr (hγ : 0 ≤ γ) {B c : ℝ} (hc : BoundAt M T γ R B c) (t : ℕ) (s : PHist t) :
    Integrable (fun z => Q M T γ c R t s z (thr c z)) (M.kZ t s) := by
  refine ⟨(measurable_Q_thr c c t s).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (hc.all t s) ENNReal.ofReal_lt_top)
  rw [lintegral_contLaw_forced M c t s _ (measurable_absRetFrom T γ R t)]
  refine lintegral_mono (fun z => ?_)
  exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono (enorm_retFrom_le T hγ R t))
variable (M T γ R) in
def Jmp (c : ℝ) (t : ℕ) (s : PHist t) (z : EReal) : ℝ :=
  Q M T γ c R t s z true - Q M T γ c R t s z false
lemma measurable_Jmp (c : ℝ) (t : ℕ) (s : PHist t) : Measurable (Jmp M T γ R c t s) :=
  (measurable_Q_at c t s true).sub (measurable_Q_at c t s false)
lemma strip_eq (hγ : 0 ≤ γ) {B c : ℝ} (hc : BoundAt M T γ R B c) (c' : ℝ) (t : ℕ) (s : PHist t)
    (hJ : IntegrableOn (Jmp M T γ R c t s)
      ((fun x : ℝ => (x : EReal)) '' Set.Ico (min c c') (max c c')) (M.kZ t s)) :
    strip M T γ R c c' t s = (if c' < c then 1 else -1) *
      ∫ z in (fun x : ℝ => (x : EReal)) '' Set.Ico (min c c') (max c c'), Jmp M T γ R c t s z ∂M.kZ t s := by
  set S := (fun x : ℝ => (x : EReal)) '' Set.Ico (min c c') (max c c') with hS
  have hSm : MeasurableSet S := measurableSet_image_coe measurableSet_Ico
  have hsw : ∀ z, Q M T γ c R t s z (thr c' z)
      = Q M T γ c R t s z (thr c z) + S.indicator
          (fun z => (if c' < c then 1 else -1) * Jmp M T γ R c t s z) z := by
    intro z
    have := thr_switch c c' (fun z a => Q M T γ c R t s z a) z
    have e : (fun z => (if c' < c then (1:ℝ) else -1) * Jmp M T γ R c t s z)
        = (fun z => (if c' < c then 1 else -1) * (Q M T γ c R t s z true - Q M T γ c R t s z false)) := rfl
    rw [e, ← this]; ring
  have hind : Integrable (S.indicator (fun z => (if c' < c then (1:ℝ) else -1) * Jmp M T γ R c t s z))
      (M.kZ t s) := (integrable_indicator_iff hSm).mpr (hJ.const_mul _)
  unfold strip
  simp_rw [hsw]
  rw [integral_add (integrable_Q_thr hγ hc t s) hind, integral_indicator hSm, integral_const_mul]
  ring
lemma lintegral_Jmp_le {c η B' : ℝ} (t : ℕ) (s : PHist t) (f : ℝ → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hd : ∀ I : Set ℝ, MeasurableSet I →
      M.kZ t s ((fun x : ℝ => (x : EReal)) '' I) = ∫⁻ x in I, ENNReal.ofReal (f x))
    (hJbd : ∀ x : ℝ, |x - c| ≤ η → |Jmp M T γ R c t s x| * f x ≤ B') (c' : ℝ) (hc' : |c' - c| ≤ η) :
    ∫⁻ z in (fun x : ℝ => (x : EReal)) '' Set.Ico (min c c') (max c c'), ‖Jmp M T γ R c t s z‖ₑ ∂M.kZ t s
      ≤ ENNReal.ofReal (B' * |c' - c|) := by
  refine (lintegral_image_coe_le (M.kZ t s) f hd _ (measurable_Jmp c t s).enorm _ measurableSet_Ico).trans ?_
  have hB'0 : 0 ≤ B' := le_trans (mul_nonneg (abs_nonneg _) (hf0 c)) (hJbd c (by rw [sub_self, abs_zero]; exact le_trans (abs_nonneg _) hc'))
  calc ∫⁻ x in Set.Ico (min c c') (max c c'), ‖Jmp M T γ R c t s x‖ₑ * ENNReal.ofReal (f x)
      ≤ ∫⁻ x in Set.Ico (min c c') (max c c'), ENNReal.ofReal B' := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ico).mpr (Filter.Eventually.of_forall
          (fun x hx => ?_)))
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hJbd x ((Ico_minmax_dist hx).trans hc'))
    _ = ENNReal.ofReal (B' * |c' - c|) := by
        rw [setLIntegral_const, volume_Ico_minmax, ← ENNReal.ofReal_mul hB'0]
lemma integrableOn_Jmp {c η B' : ℝ} (t : ℕ) (s : PHist t) (f : ℝ → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hd : ∀ I : Set ℝ, MeasurableSet I →
      M.kZ t s ((fun x : ℝ => (x : EReal)) '' I) = ∫⁻ x in I, ENNReal.ofReal (f x))
    (hJbd : ∀ x : ℝ, |x - c| ≤ η → |Jmp M T γ R c t s x| * f x ≤ B') (c' : ℝ) (hc' : |c' - c| ≤ η) :
    IntegrableOn (Jmp M T γ R c t s)
      ((fun x : ℝ => (x : EReal)) '' Set.Ico (min c c') (max c c')) (M.kZ t s) :=
  ⟨(measurable_Jmp c t s).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_Jmp_le t s f hf0 hd hJbd c' hc') ENNReal.ofReal_lt_top⟩
lemma abs_strip_le (hγ : 0 ≤ γ) {B c η B' : ℝ} (hc : BoundAt M T γ R B c) (t : ℕ) (s : PHist t)
    (f : ℝ → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hd : ∀ I : Set ℝ, MeasurableSet I →
      M.kZ t s ((fun x : ℝ => (x : EReal)) '' I) = ∫⁻ x in I, ENNReal.ofReal (f x))
    (hJbd : ∀ x : ℝ, |x - c| ≤ η → |Jmp M T γ R c t s x| * f x ≤ B') (c' : ℝ) (hc' : |c' - c| ≤ η) :
    |strip M T γ R c c' t s| ≤ B' * |c' - c| := by
  have hB'0 : 0 ≤ B' := le_trans (mul_nonneg (abs_nonneg _) (hf0 c)) (hJbd c (by rw [sub_self, abs_zero]; exact le_trans (abs_nonneg _) hc'))
  rw [strip_eq hγ hc c' t s (integrableOn_Jmp t s f hf0 hd hJbd c' hc'), abs_mul]
  have h1 : |(if c' < c then (1:ℝ) else -1)| = 1 := by split_ifs <;> simp
  rw [h1, one_mul]
  have h2 := (enorm_integral_le_lintegral_enorm _).trans (lintegral_Jmp_le t s f hf0 hd hJbd c' hc')
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB'0 (abs_nonneg _))] at h2
  exact h2
lemma strip_quot_tendsto (hγ : 0 ≤ γ) {B c η B' : ℝ} (hη : 0 < η) (hc : BoundAt M T γ R B c) (t : ℕ)
    (s : PHist t) (f : ℝ → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hd : ∀ I : Set ℝ, MeasurableSet I →
      M.kZ t s ((fun x : ℝ => (x : EReal)) '' I) = ∫⁻ x in I, ENNReal.ofReal (f x))
    (hJbd : ∀ x : ℝ, |x - c| ≤ η → |Jmp M T γ R c t s x| * f x ≤ B')
    (hfc : ContinuousAt f c)
    (hQc : ∀ a : Bool, ContinuousAt (fun z : ℝ => Q M T γ c R t s (z : EReal) a) c) :
    Tendsto (fun c' => (c' - c)⁻¹ * strip M T γ R c c' t s) (𝓝[≠] c)
      (𝓝 (-(dQ M T γ c R t s * f c))) := by
  have hJc : ContinuousAt (fun x : ℝ => Jmp M T γ R c t s x) c := (hQc true).sub (hQc false)
  have hlim := diffquot (M.kZ t s) f hd hf0 (Jmp M T γ R c t s) (measurable_Jmp c t s) c hfc hJc
  have hlim' := hlim.neg
  have hev : ∀ᶠ c' in 𝓝[≠] c, -(|c' - c|⁻¹ *
      ∫ z in (fun x : ℝ => (x : EReal)) '' Set.Ico (min c c') (max c c'), Jmp M T γ R c t s z ∂M.kZ t s)
      = (c' - c)⁻¹ * strip M T γ R c c' t s := by
    have h1 : ∀ᶠ c' in 𝓝[≠] c, |c' - c| ≤ η := by
      have : ∀ᶠ c' in 𝓝 c, |c' - c| ≤ η := by
        have := Metric.closedBall_mem_nhds c hη
        filter_upwards [this] with c' hc'
        rwa [Metric.mem_closedBall, Real.dist_eq] at hc'
      exact nhdsWithin_le_nhds this
    filter_upwards [h1, self_mem_nhdsWithin] with c' hc' hne
    have hne' : c' ≠ c := hne
    rw [strip_eq hγ hc c' t s (integrableOn_Jmp t s f hf0 hd hJbd c' hc')]
    by_cases hlt : c' < c
    · have : |c' - c| = -(c' - c) := abs_of_neg (by linarith)
      rw [if_pos hlt, this, inv_neg]; ring
    · have hgt : c < c' := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne')
      have : |c' - c| = c' - c := abs_of_pos (by linarith)
      rw [if_neg hlt, this]; ring
  have := hlim'.congr' hev
  convert this using 2
  simp [dQ, Jmp]
lemma kZ_strip_real_le {c η Bf : ℝ} (t : ℕ) (s : PHist t) (f : ℝ → ℝ)
    (hd : ∀ I : Set ℝ, MeasurableSet I →
      M.kZ t s ((fun x : ℝ => (x : EReal)) '' I) = ∫⁻ x in I, ENNReal.ofReal (f x))
    (hfb : ∀ x : ℝ, |x - c| ≤ η → f x ≤ Bf) (hBf : 0 ≤ Bf) (c' : ℝ) (hc' : |c' - c| ≤ η) :
    (M.kZ t s).real ((fun x : ℝ => (x : EReal)) '' Set.Ico (min c c') (max c c')) ≤ Bf * |c' - c| := by
  have h1 : M.kZ t s ((fun x : ℝ => (x : EReal)) '' Set.Ico (min c c') (max c c'))
      ≤ ENNReal.ofReal (Bf * |c' - c|) := by
    rw [hd _ measurableSet_Ico, ENNReal.ofReal_mul hBf, ← volume_Ico_minmax, ← setLIntegral_const]
    exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ico).mpr (Filter.Eventually.of_forall
      (fun x hx => ENNReal.ofReal_le_ofReal (hfb x ((Ico_minmax_dist hx).trans hc')))))
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hBf (abs_nonneg _)) h1
lemma step_diff_le {c η Bf : ℝ} (t : ℕ) (s : PHist t) (f : ℝ → ℝ)
    (hd : ∀ I : Set ℝ, MeasurableSet I →
      M.kZ t s ((fun x : ℝ => (x : EReal)) '' I) = ∫⁻ x in I, ENNReal.ofReal (f x))
    (hfb : ∀ x : ℝ, |x - c| ≤ η → f x ≤ Bf) (hBf : 0 ≤ Bf) (c' : ℝ) (hc' : |c' - c| ≤ η)
    (φ : PHist (t+1) → ℝ) (hφ : StronglyMeasurable φ) (Mφ : ℝ) (hMφ : ∀ x, |φ x| ≤ Mφ) :
    |∫ o, φ (Fin.snoc s o) ∂stepKernel M c' t s - ∫ o, φ (Fin.snoc s o) ∂stepKernel M c t s|
      ≤ 2 * Mφ * (Bf * |c' - c|) := by
  have hM0 : 0 ≤ Mφ := le_trans (abs_nonneg _) (hMφ (fun _ => default))
  set h : PHist t × EReal × Bool → ℝ :=
    fun p' => ∫ y, φ (Fin.snoc p'.1 (p'.2.1, p'.2.2, y)) ∂M.kY t p' with hh
  have hhm : StronglyMeasurable h :=
    StronglyMeasurable.integral_kernel_prod_right' (κ := M.kY t)
      (f := fun q' => φ (Fin.snoc q'.1.1 (q'.1.2.1, q'.1.2.2, q'.2)))
      (hφ.comp_measurable ((measurable_snoc t).comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd)))))
  have hhb : ∀ p', |h p'| ≤ Mφ := by
    intro p'
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := Mφ) (Filter.Eventually.of_forall
      (fun y => ?_))).trans (by simp)
    rw [Real.norm_eq_abs]; exact hMφ _
  have hint : ∀ q, Integrable (fun o => φ (Fin.snoc s o)) (stepKernel M q t s) := fun q =>
    integrable_bdd_step q t s φ hφ Mφ hMφ
  have hmeas : StronglyMeasurable (fun o => φ (Fin.snoc s o)) :=
    hφ.comp_measurable (measurable_snocAt t s)
  have hhthr : ∀ q : ℝ, Measurable (fun z : EReal => h (s, z, thr q z)) := by
    intro q
    have hg : Measurable (fun z : EReal => ((s, z, thr q z) : PHist t × EReal × Bool)) :=
      measurable_const.prodMk (measurable_id.prodMk (measurable_thr q))
    have h2 := hhm.measurable.comp hg
    exact h2
  have hhi : ∀ q : ℝ, Integrable (fun z : EReal => h (s, z, thr q z)) (M.kZ t s) := fun q =>
    Integrable.of_bound (C := Mφ) (hhthr q).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => by rw [Real.norm_eq_abs]; exact hhb _))
  rw [integral_stepKernel M c' t s _ hmeas (hint c'), integral_stepKernel M c t s _ hmeas (hint c)]
  change |∫ z, h (s, z, thr c' z) ∂M.kZ t s - ∫ z, h (s, z, thr c z) ∂M.kZ t s| ≤ _
  rw [← integral_sub (hhi c') (hhi c)]
  set S := (fun x : ℝ => (x : EReal)) '' Set.Ico (min c c') (max c c') with hS
  have hSm : MeasurableSet S := measurableSet_image_coe measurableSet_Ico
  have hpt : ∀ z, ‖h (s, z, thr c' z) - h (s, z, thr c z)‖ ≤ S.indicator (fun _ => 2 * Mφ) z := by
    intro z
    have := thr_switch c c' (fun z a => h (s, z, a)) z
    rw [this, Real.norm_eq_abs]
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, abs_mul]
      have h1 : |(if c' < c then (1:ℝ) else -1)| = 1 := by split_ifs <;> simp
      rw [h1, one_mul]
      have := abs_sub (h (s, z, true)) (h (s, z, false))
      have := hhb (s, z, true); have := hhb (s, z, false)
      linarith
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, abs_zero]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const (2 * Mφ)).indicator hSm)
    (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (kZ_strip_real_le t s f hd hfb hBf c' hc') (by linarith)
lemma St_zero (ω : ℕ → Obs) : St ω 0 = Fin.elim0 := funext (fun j => j.elim0)
lemma measurable_St (t : ℕ) : Measurable (fun ω : ℕ → Obs => St ω t) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
lemma tv_bound {c η Bf : ℝ} (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (hd : ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ s : PHist t, ∀ I : Set ℝ, MeasurableSet I →
      M.kZ t s ((fun x : ℝ => (x : EReal)) '' I) = ∫⁻ x in I, ENNReal.ofReal (f t s x))
    (hfb : ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ s : PHist t, ∀ x : ℝ, |x - c| ≤ η → f t s x ≤ Bf)
    (hBf : 0 ≤ Bf) (c' : ℝ) (hc' : |c' - c| ≤ η) :
    ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ (φ : PHist t → ℝ), StronglyMeasurable φ → ∀ Mφ : ℝ,
      (∀ x, |φ x| ≤ Mφ) →
      |∫ ω, φ (St ω t) ∂law M c' - ∫ ω, φ (St ω t) ∂law M c| ≤ 2 * Mφ * t * (Bf * |c' - c|) := by
  intro t
  induction t with
  | zero =>
    intro _ φ _ Mφ _
    simp [St_zero]
  | succ t ih =>
    intro ht φ hφ Mφ hMφ
    have ht' : (t : ℕ∞) ≤ T := le_trans (by exact_mod_cast Nat.le_succ t) ht
    have hM0 : 0 ≤ Mφ := le_trans (abs_nonneg _) (hMφ (fun _ => default))
    set ψ : ℝ → PHist t → ℝ := fun q s => ∫ o, φ (Fin.snoc s o) ∂stepKernel M q t s with hψ
    have hψm : ∀ q, StronglyMeasurable (ψ q) := fun q =>
      StronglyMeasurable.integral_kernel_prod_right' (κ := stepKernel M q t)
        (f := fun q' => φ (Fin.snoc q'.1 q'.2)) (hφ.comp_measurable (measurable_snoc t))
    have hψb : ∀ q s, |ψ q s| ≤ Mφ := by
      intro q s
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := Mφ) (Filter.Eventually.of_forall
        (fun y => ?_))).trans (by simp)
      rw [Real.norm_eq_abs]; exact hMφ _
    have e1 := integral_law_succ M c' t φ hφ Mφ hMφ
    have e2 := integral_law_succ M c t φ hφ Mφ hMφ
    change ∫ ω, φ (St ω (t+1)) ∂law M c' = ∫ ω, ψ c' (St ω t) ∂law M c' at e1
    change ∫ ω, φ (St ω (t+1)) ∂law M c = ∫ ω, ψ c (St ω t) ∂law M c at e2
    rw [e1, e2]
    have hi : ∀ q p, Integrable (fun ω => ψ q (St ω t)) (law M p) := fun q p =>
      Integrable.of_bound (C := Mφ) ((hψm q).comp_measurable (measurable_St t)).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hψb _ _))
    have hA : |∫ ω, ψ c' (St ω t) ∂law M c' - ∫ ω, ψ c (St ω t) ∂law M c'| ≤ 2 * Mφ * (Bf * |c' - c|) := by
      rw [← integral_sub (hi c' c') (hi c c'), ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 2 * Mφ * (Bf * |c' - c|))
        (Filter.Eventually.of_forall (fun ω => ?_))).trans (by simp)
      rw [Real.norm_eq_abs]
      exact step_diff_le t (St ω t) (f t (St ω t)) (hd t ht' _) (hfb t ht' _) hBf c' hc' φ hφ Mφ hMφ
    have hB := ih ht' (ψ c) (hψm c) Mφ (hψb c)
    have : |∫ ω, ψ c' (St ω t) ∂law M c' - ∫ ω, ψ c (St ω t) ∂law M c|
        ≤ |∫ ω, ψ c' (St ω t) ∂law M c' - ∫ ω, ψ c (St ω t) ∂law M c'|
          + |∫ ω, ψ c (St ω t) ∂law M c' - ∫ ω, ψ c (St ω t) ∂law M c| := abs_sub_le _ _ _
    push_cast
    nlinarith [abs_nonneg (c' - c)]
lemma measurable_strip_aux (c q : ℝ) (t : ℕ) :
    StronglyMeasurable (fun s : PHist t => ∫ z, Q M T γ c R t s z (thr q z) ∂M.kZ t s) := by
  have hg : Measurable (fun p' : PHist t × EReal => ((p'.1, p'.2, thr q p'.2) : PHist t × EReal × Bool)) :=
    measurable_fst.prodMk (measurable_snd.prodMk ((measurable_thr q).comp measurable_snd))
  have h2 := (measurable_Q (M := M) T γ R c t).comp_measurable hg
  exact StronglyMeasurable.integral_kernel_prod_right' (κ := M.kZ t) h2
lemma measurable_strip (c c' : ℝ) (t : ℕ) : StronglyMeasurable (strip M T γ R c c' t) :=
  (measurable_strip_aux c c' t).sub (measurable_strip_aux c c t)
theorem hasDerivAt_value_generic (hγ : DiscountOK T γ) {c η B Bf B' : ℝ}
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (hη : 0 < η) (hB : 0 ≤ B) (hBf : 0 ≤ Bf)
    (hbd : ∀ p : ℝ, |p - c| ≤ η → BoundAt M T γ R B p)
    (hf0 : ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ s : PHist t, ∀ x, 0 ≤ f t s x)
    (hd : ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ s : PHist t, ∀ I : Set ℝ, MeasurableSet I →
      M.kZ t s ((fun x : ℝ => (x : EReal)) '' I) = ∫⁻ x in I, ENNReal.ofReal (f t s x))
    (hfb : ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ s : PHist t, ∀ x : ℝ, |x - c| ≤ η → f t s x ≤ Bf)
    (hJbd : ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ s : PHist t, ∀ x : ℝ, |x - c| ≤ η →
      |Jmp M T γ R c t s x| * f t s x ≤ B')
    (hcf : ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ᵐ ω ∂(law M c), ContinuousAt (f t (St ω t)) c)
    (hcQ : ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ᵐ ω ∂(law M c), ∀ a : Bool,
      ContinuousAt (fun z : ℝ => Q M T γ c R t (St ω t) (z : EReal) a) c) :
    HasDerivAt (value M T γ R) (-gradSum M T γ c f R) c := by
  have hγ0 : 0 ≤ γ := hγ.1.le
  have hc : BoundAt M T γ R B c := hbd c (by rw [sub_self, abs_zero]; exact hη.le)
  have hB'0 : 0 ≤ B' := le_trans (mul_nonneg (abs_nonneg _) (hf0 0 (by simp) Fin.elim0 c))
    (hJbd 0 (by simp) Fin.elim0 c (by rw [sub_self, abs_zero]; exact hη.le))
  have hnear : ∀ᶠ c' in 𝓝[≠] c, |c' - c| ≤ η ∧ c' ≠ c := by
    have : ∀ᶠ c' in 𝓝 c, |c' - c| ≤ η := by
      filter_upwards [Metric.closedBall_mem_nhds c hη] with c' hc'
      rwa [Metric.mem_closedBall, Real.dist_eq] at hc'
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with c' h1 h2
    exact ⟨h1, h2⟩
  set g : ℝ → (t : ℕ) → PHist t → ℝ := fun c' t s => (c' - c)⁻¹ * strip M T γ R c c' t s with hg
  have hgm : ∀ c' t, StronglyMeasurable (g c' t) := fun c' t =>
    (measurable_strip c c' t).const_mul _
  have hgb : ∀ c', |c' - c| ≤ η → c' ≠ c → ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ s, |g c' t s| ≤ B' := by
    intro c' h1 h2 t ht s
    have hpos : 0 < |c' - c| := abs_pos.mpr (sub_ne_zero.mpr h2)
    simp only [hg]
    rw [abs_mul, abs_inv]
    have := abs_strip_le hγ0 hc t s (f t s) (hf0 t ht s) (hd t ht s) (hJbd t ht s) c' h1
    rw [inv_mul_le_iff₀ hpos]
    linarith
  set term : ℝ → ℕ → ℝ := fun c' t => ∫ ω, g c' t (St ω t) ∂law M c' with hterm
  set lim : ℕ → ℝ := fun t => -∫ ω, dQ M T γ c R t (St ω t) * f t (St ω t) c ∂law M c with hlim
  have hslope : ∀ᶠ c' in 𝓝[≠] c, (∑' t : ℕ, if (t : ℕ∞) ≤ T then γ ^ t * term c' t else 0)
      = slope (value M T γ R) c c' := by
    filter_upwards [hnear] with c' hc'
    rw [slope_def_field, pdl hγ hB hc (hbd c' hc'.1), div_eq_inv_mul, ← tsum_mul_left]
    refine tsum_congr (fun t => ?_)
    split_ifs
    · simp only [hterm, hg]
      rw [integral_const_mul]; ring
    · ring
  have hterm_lim : ∀ t : ℕ, (t : ℕ∞) ≤ T → Tendsto (fun c' => term c' t) (𝓝[≠] c) (𝓝 (lim t)) := by
    intro t ht
    have hDCT : Tendsto (fun c' => ∫ ω, g c' t (St ω t) ∂law M c) (𝓝[≠] c) (𝓝 (lim t)) := by
      have : lim t = ∫ ω, -(dQ M T γ c R t (St ω t) * f t (St ω t) c) ∂law M c := by
        simp only [hlim]; rw [integral_neg]
      rw [this]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => B') ?_ ?_ ?_ ?_
      · exact Filter.Eventually.of_forall (fun c' =>
          ((hgm c' t).comp_measurable (measurable_St t)).aestronglyMeasurable)
      · filter_upwards [hnear] with c' hc'
        exact Filter.Eventually.of_forall (fun ω => by
          rw [Real.norm_eq_abs]; exact hgb c' hc'.1 hc'.2 t ht _)
      · exact integrable_const _
      · filter_upwards [hcf t ht, hcQ t ht] with ω h1 h2
        exact strip_quot_tendsto hγ0 hη hc t (St ω t) (f t (St ω t)) (hf0 t ht _) (hd t ht _)
          (hJbd t ht _) h1 h2
    have hdiff : Tendsto (fun c' => term c' t - ∫ ω, g c' t (St ω t) ∂law M c) (𝓝[≠] c) (𝓝 0) := by
      have h0 : Tendsto (fun c' : ℝ => 2 * B' * t * (Bf * |c' - c|)) (𝓝[≠] c) (𝓝 0) := by
        have hcont : Continuous (fun c' : ℝ => 2 * B' * t * (Bf * |c' - c|)) := by fun_prop
        have := hcont.tendsto c
        simp only [sub_self, abs_zero, mul_zero] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [hnear] with c' hc'
      rw [Real.norm_eq_abs]
      exact tv_bound f hd hfb hBf c' hc'.1 t ht (g c' t) (hgm c' t) B' (hgb c' hc'.1 hc'.2 t ht)
    have := hdiff.add hDCT
    simp only [zero_add, sub_add_cancel] at this
    exact this
  have hT := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[≠] c)
    (f := fun c' (t : ℕ) => if (t : ℕ∞) ≤ T then γ ^ t * term c' t else 0)
    (g := fun (t : ℕ) => if (t : ℕ∞) ≤ T then γ ^ t * lim t else 0)
    (bound := fun (t : ℕ) => if (t : ℕ∞) ≤ T then γ ^ t * B' else 0) (summable_disc T hγ B')
    (fun (t : ℕ) => by
      by_cases ht : (t : ℕ∞) ≤ T
      · simp only [ht, ↓reduceIte]; exact (hterm_lim t ht).const_mul _
      · simp only [ht, ↓reduceIte]; exact tendsto_const_nhds)
    (by
      filter_upwards [hnear] with c' hc'
      intro t
      by_cases ht : (t : ℕ∞) ≤ T
      · simp only [ht, ↓reduceIte]
        rw [norm_mul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hγ0]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 _)
        simp only [hterm]
        refine (norm_integral_le_of_norm_le_const (C := B') (Filter.Eventually.of_forall
          (fun ω => ?_))).trans (by simp)
        rw [Real.norm_eq_abs]; exact hgb c' hc'.1 hc'.2 t ht _
      · simp [ht])
  rw [hasDerivAt_iff_tendsto_slope]
  have hgoal : (∑' t : ℕ, if (t : ℕ∞) ≤ T then γ ^ t * lim t else 0) = -gradSum M T γ c f R := by
    unfold gradSum dsum
    rw [← tsum_neg]
    refine tsum_congr (fun t => ?_)
    simp only [hlim]
    split_ifs <;> ring
  rw [← hgoal]
  exact hT.congr' hslope
lemma absRet_A_le (hγ : DiscountOK T γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℕ) (ω : ℕ → Obs), absRetFrom T γ .A t ω ≤ ENNReal.ofReal K := by
  have hγ0 : 0 ≤ γ := hγ.1.le
  refine ⟨∑' j : ℕ, (if (j : ℕ∞) ≤ T then γ ^ j * 1 else 0),
    tsum_nonneg (fun j => by split_ifs <;> positivity), fun t ω => ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by split_ifs <;> positivity) (summable_disc T hγ 1)]
  unfold absRetFrom
  refine ENNReal.tsum_le_tsum (fun j => ?_)
  by_cases h : ((t + j : ℕ) : ℕ∞) ≤ T
  · have hj : (j : ℕ∞) ≤ T := le_trans (by exact_mod_cast Nat.le_add_left j t) h
    rw [if_pos h, if_pos hj, mul_one]
    have hA : ‖Resp.at .A ω (t + j)‖ₑ ≤ 1 := by
      show ‖At ω (t + j)‖ₑ ≤ 1
      unfold At; split_ifs <;> simp
    calc ENNReal.ofReal (γ ^ j) * ‖Resp.at .A ω (t + j)‖ₑ ≤ ENNReal.ofReal (γ ^ j) * 1 := by gcongr
      _ = _ := mul_one _
  · rw [if_neg h]; exact bot_le
lemma boundAt_of_pointwise {K : ℝ} (hK : ∀ (t : ℕ) (ω : ℕ → Obs), absRetFrom T γ R t ω ≤ ENNReal.ofReal K)
    (p : ℝ) : BoundAt M T γ R K p := by
  intro t _ s
  calc ∫⁻ ω, absRetFrom T γ R t ω ∂contLaw M p t s ≤ ∫⁻ _ω, ENNReal.ofReal K ∂contLaw M p t s :=
        lintegral_mono (fun ω => hK t ω)
    _ = ENNReal.ofReal K := by simp
lemma abs_Q_le_of_pointwise (hγ0 : 0 ≤ γ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (t : ℕ) (ω : ℕ → Obs), absRetFrom T γ R t ω ≤ ENNReal.ofReal K)
    (p : ℝ) (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) : |Q M T γ p R t s z a| ≤ K := by
  have h1 : ‖Q M T γ p R t s z a‖ₑ ≤ ENNReal.ofReal K := by
    unfold Q
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ ω, ‖retFrom T γ R t ω‖ₑ ∂forcedLaw M p t s z a
        ≤ ∫⁻ _ω, ENNReal.ofReal K ∂forcedLaw M p t s z a :=
          lintegral_mono (fun ω => (enorm_retFrom_le T hγ0 R t ω).trans (hK t ω))
      _ = ENNReal.ofReal K := by simp
  rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hK0] at h1
end DynThreshRD.TH3
open DynThreshRD DynThreshRD.TH3
theorem solution (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (hγ : DiscountOK T γ) (hA3 : Assumption3 M T γ c f) (hA4 : Assumption4 M T γ c f)
    (h8 : IntegrabilityCond8 M T γ c f) :
    HasDerivAt (value M T γ .Y) (-gradSum M T γ c f .Y) c ∧
    HasDerivAt (value M T γ .A) (-gradSum M T γ c f .A) c ∧
    tauRD6 M T γ c = ratio9 M T γ c f := by
  obtain ⟨hdens, hcf, _⟩ := hA3
  obtain ⟨hcQ, _⟩ := hA4
  obtain ⟨η, hη, B8, hi, hii⟩ := h8
  have hγ0 : 0 ≤ γ := hγ.1.le
  have hf0 : ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ s : PHist t, ∀ x, 0 ≤ f t s x := fun t ht s => (hdens t ht s).1
  have hd : ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ s : PHist t, ∀ I : Set ℝ, MeasurableSet I →
      M.kZ t s ((fun x : ℝ => (x : EReal)) '' I) = ∫⁻ x in I, ENNReal.ofReal (f t s x) :=
    fun t ht s => (hdens t ht s).2
  have hfb : ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ s : PHist t, ∀ x : ℝ, |x - c| ≤ η → f t s x ≤ max B8 0 := by
    intro t ht s x hx
    have h1 := hii t ht s x hx
    have h2 : f t s x ≤ max |Q M T γ c .Y t s x true - Q M T γ c .Y t s x false| 1 * f t s x :=
      le_mul_of_one_le_left (hf0 t ht s x) (le_max_right _ _)
    exact (h2.trans h1).trans (le_max_left _ _)
  have hcQR : ∀ R : Resp, ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ᵐ ω ∂(law M c), ∀ a : Bool,
      ContinuousAt (fun z : ℝ => Q M T γ c R t (St ω t) (z : EReal) a) c := by
    intro R t ht
    filter_upwards [hcQ t ht] with ω hω
    exact fun a => hω R a
  have hY : HasDerivAt (value M T γ .Y) (-gradSum M T γ c f .Y) c := by
    refine hasDerivAt_value_generic (B' := max B8 0) hγ f hη (le_max_right B8 0) (le_max_right B8 0)
      ?_ hf0 hd hfb ?_ hcf (hcQR .Y)
    · intro p hp t ht s
      exact (hi t ht s p hp).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · intro t ht s x hx
      have h1 := hii t ht s x hx
      have h2 : |Jmp M T γ .Y c t s x| * f t s x
          ≤ max |Q M T γ c .Y t s x true - Q M T γ c .Y t s x false| 1 * f t s x :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hf0 t ht s x)
      exact (h2.trans h1).trans (le_max_left _ _)
  obtain ⟨K, hK0, hK⟩ := absRet_A_le (T := T) hγ
  have hA : HasDerivAt (value M T γ .A) (-gradSum M T γ c f .A) c := by
    refine hasDerivAt_value_generic (B' := 2 * K * max B8 0) hγ f hη hK0 (le_max_right B8 0)
      (fun p _ => boundAt_of_pointwise hK p) hf0 hd hfb ?_ hcf (hcQR .A)
    intro t ht s x hx
    have hJ : |Jmp M T γ .A c t s x| ≤ 2 * K := by
      unfold Jmp
      have h1 := abs_Q_le_of_pointwise (M := M) hγ0 hK0 hK c t s x true
      have h2 := abs_Q_le_of_pointwise (M := M) hγ0 hK0 hK c t s x false
      have := abs_sub (Q M T γ c .A t s x true) (Q M T γ c .A t s x false)
      linarith
    calc |Jmp M T γ .A c t s x| * f t s x ≤ (2 * K) * max B8 0 :=
          mul_le_mul hJ (hfb t ht s x hx) (hf0 t ht s x) (by linarith)
      _ = 2 * K * max B8 0 := rfl
  refine ⟨hY, hA, ?_⟩
  unfold tauRD6 ratio9
  rw [hY.deriv, hA.deriv, neg_div_neg_eq]
