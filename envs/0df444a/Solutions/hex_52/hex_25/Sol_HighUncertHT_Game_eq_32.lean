-- Prove2me | solution 1 for HighUncertHT.Game.eq_32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:46:29.181972+00:00
-- url     : https://prove2.me/submissions/ae9a4e2b-a34e-428d-a45d-6b603fef85e5

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control
import Theorems.hex_b4.hex_86.Thm_HighUncertHT_Game_Kn_bounded
import Theorems.hex_3b.hex_fe.Thm_AzumaWeightedSums_IteratedLog_doob_Lp_maximal

open MeasureTheory ProbabilityTheory Filter Topology Preorder
open scoped ENNReal

namespace HighUncertHT.Game.L4m

variable {L : ℕ} {S : Setting L} {n : ℕ} (f : AdversaryControl S n)

abbrev Ω (L : ℕ) := ℕ → Fin L → ℝ
abbrev Hist (L : ℕ) (m : ℕ) := (i : Finset.Iic m) → (Fin L → ℝ)

instance (f : AdversaryControl S n) : IsProbabilityMeasure f.law := by
  unfold AdversaryControl.law; infer_instance

lemma joint_eq (m : ℕ) :
    f.law.map (fun x => (frestrictLe m x, x (m + 1))) = f.law.map (frestrictLe m) ⊗ₘ f.kernel m := by
  unfold AdversaryControl.law
  exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm

lemma measurable_joint (m : ℕ) :
    Measurable (fun x : Ω L => (frestrictLe m x, x (m + 1))) := by fun_prop

lemma lintegral_joint (m : ℕ) {F : Hist L m × (Fin L → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (frestrictLe m ω, ω (m + 1)) ∂f.law =
      ∫⁻ x, ∫⁻ y, F (x, y) ∂(f.kernel m x) ∂(f.law.map (frestrictLe m)) := by
  rw [← lintegral_map hF (measurable_joint m), joint_eq, Measure.lintegral_compProd hF]

lemma integral_joint (m : ℕ) {F : Hist L m × (Fin L → ℝ) → ℝ} (hF : StronglyMeasurable F)
    (hint : Integrable (fun ω => F (frestrictLe m ω, ω (m + 1))) f.law) :
    ∫ ω, F (frestrictLe m ω, ω (m + 1)) ∂f.law =
      ∫ x, ∫ y, F (x, y) ∂(f.kernel m x) ∂(f.law.map (frestrictLe m)) := by
  have hint' : Integrable F (f.law.map (fun x => (frestrictLe m x, x (m + 1)))) :=
    (integrable_map_measure hF.aestronglyMeasurable (measurable_joint m).aemeasurable).2 hint
  rw [← integral_map (measurable_joint m).aemeasurable hF.aestronglyMeasurable]
  rw [joint_eq] at hint' ⊢
  exact Measure.integral_compProd hint'

/-! ### Moments of a single class member -/

lemma moments {π : ProbabilityMeasure ℝ} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h4 : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(π : Measure ℝ) ≤ M) :
    Integrable (fun x : ℝ => x ^ 4) (π : Measure ℝ) := by
  refine ⟨(continuous_pow 4).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ x, ‖x ^ 4‖ₑ ∂(π : Measure ℝ) = ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(π : Measure ℝ) := by
        congr 1; funext x
        rw [Real.enorm_eq_ofReal (by positivity)]
    _ ≤ M := h4
    _ < ⊤ := hM.lt_top

lemma abs_le_one_add_pow4 (x : ℝ) : |x| ≤ 1 + x ^ 4 := by
  rcases le_or_gt |x| 1 with h | h
  · have : 0 ≤ x ^ 4 := by positivity
    linarith
  · have h1 : |x| ≤ |x| ^ 4 := by
      have : 1 ≤ |x| ^ 3 := one_le_pow₀ h.le
      nlinarith [abs_nonneg x]
    rw [show x ^ 4 = |x| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
    linarith

lemma sq_le_one_add_pow4 (x : ℝ) : x ^ 2 ≤ 1 + x ^ 4 := by
  nlinarith [sq_nonneg (x ^ 2 - 1)]

lemma integrable_id_sq {π : ProbabilityMeasure ℝ} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h4 : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(π : Measure ℝ) ≤ M) :
    Integrable (fun x : ℝ => x) (π : Measure ℝ) ∧ Integrable (fun x : ℝ => x ^ 2) (π : Measure ℝ) := by
  have hint1 : Integrable (fun x : ℝ => 1 + x ^ 4) (π : Measure ℝ) :=
    (integrable_const 1).add (moments hM h4)
  exact ⟨hint1.mono' continuous_id.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using abs_le_one_add_pow4 x),
    hint1.mono' (continuous_pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact sq_le_one_add_pow4 x)⟩


/-! ### Conditional moments of the next job size -/

lemma kmap (m : ℕ) (x : Hist L m) (ℓ : Fin L) :
    (f.kernel m x).map (fun y => y ℓ) = (f.policy m x ℓ : Measure ℝ) := by
  classical
  rw [f.kernel_eq]
  rw [show (fun y : Fin L → ℝ => y ℓ) = Function.eval ℓ from rfl, Measure.pi_map_eval]
  simp

lemma kint (m : ℕ) (x : Hist L m) (ℓ : Fin L) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : Integrable φ (f.policy m x ℓ : Measure ℝ)) :
    Integrable (fun y : Fin L → ℝ => φ (y ℓ)) (f.kernel m x) := by
  rw [← kmap f m x ℓ] at h
  exact (integrable_map_measure hφ.aestronglyMeasurable (measurable_pi_apply ℓ).aemeasurable).1 h

lemma kintegral (m : ℕ) (x : Hist L m) (ℓ : Fin L) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ y, φ (y ℓ) ∂(f.kernel m x) = ∫ z, φ z ∂(f.policy m x ℓ : Measure ℝ) := by
  rw [← kmap f m x ℓ, integral_map (measurable_pi_apply ℓ).aemeasurable hφ.aestronglyMeasurable]

lemma klintegral (m : ℕ) (x : Hist L m) (ℓ : Fin L) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y, φ (y ℓ) ∂(f.kernel m x) = ∫⁻ z, φ z ∂(f.policy m x ℓ : Measure ℝ) := by
  rw [← kmap f m x ℓ, lintegral_map hφ (measurable_pi_apply ℓ)]


lemma ae_nonneg_policy (m : ℕ) (x : Hist L m) (ℓ : Fin L) :
    ∀ᵐ z ∂(f.policy m x ℓ : Measure ℝ), 0 ≤ z := by
  rw [ae_iff]
  have : {z : ℝ | ¬ 0 ≤ z} = Set.Iio 0 := by ext z; simp
  rw [this]
  exact S.cls_support n ℓ _ (f.policy_mem m x ℓ)

lemma mean_eq_lintegral (m : ℕ) (x : Hist L m) (ℓ : Fin L) :
    mean (f.policy m x ℓ) = (∫⁻ y, ENNReal.ofReal (y ℓ) ∂(f.kernel m x)).toReal := by
  rw [klintegral f m x ℓ ENNReal.measurable_ofReal, mean,
    integral_eq_lintegral_of_nonneg_ae (ae_nonneg_policy f m x ℓ) aestronglyMeasurable_id]

lemma measurable_mean (m : ℕ) (ℓ : Fin L) :
    Measurable (fun x : Hist L m => mean (f.policy m x ℓ)) := by
  have h : Measurable (fun x : Hist L m => ∫⁻ y, ENNReal.ofReal (y ℓ) ∂(f.kernel m x)) :=
    Measurable.lintegral_kernel (ENNReal.measurable_ofReal.comp (measurable_pi_apply ℓ))
  convert h.ennreal_toReal using 1
  funext x
  exact mean_eq_lintegral f m x ℓ

/-! ### The centered partial sums -/

/-- centered `(m+1)`-st job size `J̄_{m+1} = J_{m+1} - ξ_{m+1}` of type `ℓ` -/
noncomputable def D (ℓ : Fin L) (m : ℕ) (ω : Ω L) : ℝ :=
  ω (m + 1) ℓ - mean (f.policy m (frestrictLe m ω) ℓ)

/-- the martingale `Σ_{k ≤ K} J̄_k` -/
noncomputable def Mart (ℓ : Fin L) (K : ℕ) (ω : Ω L) : ℝ :=
  ∑ m ∈ Finset.range K, D f ℓ m ω

lemma measurable_frestrictLe_piLE {m k : ℕ} (h : m ≤ k) :
    Measurable[Filtration.piLE (X := fun _ : ℕ => Fin L → ℝ) k] (frestrictLe (π := fun _ : ℕ => Fin L → ℝ) m) := by
  rw [Filtration.piLE_eq_comap_frestrictLe, ← frestrictLe₂_comp_frestrictLe h]
  exact (measurable_frestrictLe₂ h).comp (comap_measurable _)

lemma measurable_coord_piLE {j k : ℕ} (h : j ≤ k) :
    Measurable[Filtration.piLE (X := fun _ : ℕ => Fin L → ℝ) k] (fun ω : Ω L => ω j) := by
  have : (fun ω : Ω L => ω j) = (fun x : Hist L k => x ⟨j, Finset.mem_Iic.2 h⟩) ∘ frestrictLe k := rfl
  rw [this, Filtration.piLE_eq_comap_frestrictLe]
  exact (measurable_pi_apply _).comp (comap_measurable _)

lemma measurable_D_piLE (ℓ : Fin L) {m k : ℕ} (h : m + 1 ≤ k) :
    Measurable[Filtration.piLE (X := fun _ : ℕ => Fin L → ℝ) k] (D f ℓ m) := by
  unfold D
  exact ((measurable_pi_apply ℓ).comp (measurable_coord_piLE h)).sub
    ((measurable_mean f m ℓ).comp (measurable_frestrictLe_piLE (by omega)))

lemma measurable_D (ℓ : Fin L) (m : ℕ) : Measurable (D f ℓ m) :=
  (measurable_D_piLE f ℓ le_rfl).mono (Filtration.piLE.le _) le_rfl

lemma measurable_Mart_piLE (ℓ : Fin L) (K : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ => Fin L → ℝ) K] (Mart f ℓ K) := by
  unfold Mart
  exact Finset.measurable_sum _ fun m hm => measurable_D_piLE f ℓ (by
    rw [Finset.mem_range] at hm; omega)

lemma measurable_Mart (ℓ : Fin L) (K : ℕ) : Measurable (Mart f ℓ K) :=
  (measurable_Mart_piLE f ℓ K).mono (Filtration.piLE.le _) le_rfl


/-! ### Second moments and the martingale property -/

lemma policy_int (m : ℕ) (x : Hist L m) (ℓ : Fin L) :
    Integrable (fun z : ℝ => z) (f.policy m x ℓ : Measure ℝ) ∧
      Integrable (fun z : ℝ => z ^ 2) (f.policy m x ℓ : Measure ℝ) := by
  obtain ⟨M, hM, h4⟩ := S.moment4
  exact integrable_id_sq hM (h4 n ℓ _ (f.policy_mem m x ℓ))

lemma inner_sq (m : ℕ) (x : Hist L m) (ℓ : Fin L) :
    ∫⁻ y, ENNReal.ofReal ((y ℓ - mean (f.policy m x ℓ)) ^ 2) ∂(f.kernel m x) =
      ENNReal.ofReal (2 * halfVar (f.policy m x ℓ)) := by
  obtain ⟨h1, h2⟩ := policy_int f m x ℓ
  set c := mean (f.policy m x ℓ)
  rw [klintegral f m x ℓ (φ := fun z => ENNReal.ofReal ((z - c) ^ 2))
    (ENNReal.measurable_ofReal.comp ((measurable_id.sub measurable_const).pow_const 2))]
  have hint : Integrable (fun z : ℝ => (z - c) ^ 2) (f.policy m x ℓ : Measure ℝ) := by
    refine ((h2.const_mul 2).add (integrable_const (2 * c ^ 2))).mono'
      ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (z + c)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z => sq_nonneg _)]
  congr 1
  unfold halfVar
  ring

lemma lintegral_D_sq (ℓ : Fin L) (m : ℕ) {B : ℝ}
    (hB : ∀ π ∈ S.cls n ℓ, halfVar π ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (D f ℓ m ω ^ 2) ∂f.law ≤ ENNReal.ofReal (2 * B) := by
  have hF : Measurable (fun p : Hist L m × (Fin L → ℝ) =>
      ENNReal.ofReal ((p.2 ℓ - mean (f.policy m p.1 ℓ)) ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((((measurable_pi_apply ℓ).comp measurable_snd).sub
      ((measurable_mean f m ℓ).comp measurable_fst)).pow_const 2)
  have := lintegral_joint f m hF
  simp only at this
  unfold D
  rw [this]
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((y ℓ - mean (f.policy m x ℓ)) ^ 2) ∂(f.kernel m x)
        ∂(f.law.map (frestrictLe m))
      ≤ ∫⁻ x, ENNReal.ofReal (2 * B) ∂(f.law.map (frestrictLe m)) := by
        refine lintegral_mono fun x => ?_
        rw [inner_sq]
        exact ENNReal.ofReal_le_ofReal (by linarith [hB _ (f.policy_mem m x ℓ)])
    _ = ENNReal.ofReal (2 * B) := by
        rw [lintegral_const, Measure.map_apply (measurable_frestrictLe m) MeasurableSet.univ]
        simp

lemma memLp_D (ℓ : Fin L) (m : ℕ) {B : ℝ} (hB : ∀ π ∈ S.cls n ℓ, halfVar π ≤ B) :
    MemLp (D f ℓ m) 2 f.law := by
  rw [memLp_two_iff_integrable_sq (measurable_D f ℓ m).aestronglyMeasurable]
  refine ⟨((measurable_D f ℓ m).pow_const 2).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ ω, ‖D f ℓ m ω ^ 2‖ₑ ∂f.law = ∫⁻ ω, ENNReal.ofReal (D f ℓ m ω ^ 2) ∂f.law := by
        congr 1; funext ω; rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    _ ≤ ENNReal.ofReal (2 * B) := lintegral_D_sq f ℓ m hB
    _ < ⊤ := ENNReal.ofReal_lt_top

lemma integral_ind_D (ℓ : Fin L) (m : ℕ) {B : ℝ} (hB : ∀ π ∈ S.cls n ℓ, halfVar π ≤ B)
    {s' : Set (Hist L m)} (hs' : MeasurableSet s') :
    ∫ ω, s'.indicator (fun _ => (1 : ℝ)) (frestrictLe m ω) * D f ℓ m ω ∂f.law = 0 := by
  have hDi : Integrable (D f ℓ m) f.law := (memLp_D f ℓ m hB).integrable one_le_two
  set F : Hist L m × (Fin L → ℝ) → ℝ :=
    fun p => s'.indicator (fun _ => (1 : ℝ)) p.1 * (p.2 ℓ - mean (f.policy m p.1 ℓ)) with hFdef
  have hFm : Measurable F :=
    ((measurable_const.indicator hs').comp measurable_fst).mul
      (((measurable_pi_apply ℓ).comp measurable_snd).sub ((measurable_mean f m ℓ).comp measurable_fst))
  have hint : Integrable (fun ω => F (frestrictLe m ω, ω (m + 1))) f.law := by
    refine hDi.norm.mono' (hFm.comp (measurable_joint m)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simp only [hFdef, Function.comp_apply, Real.norm_eq_abs, D]
    by_cases h : frestrictLe m ω ∈ s' <;> simp [h]
  have := integral_joint f m hFm.stronglyMeasurable hint
  simp only [hFdef] at this
  unfold D
  rw [this]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  obtain ⟨h1, _⟩ := policy_int f m x ℓ
  have hk := kint f m x ℓ (φ := fun z => z) continuous_id h1
  simp only [Pi.zero_apply]
  rw [integral_const_mul, integral_sub hk (integrable_const _), integral_const,
    kintegral f m x ℓ (φ := fun z => z) continuous_id]
  simp [mean]

lemma martingale_Mart (ℓ : Fin L) {B : ℝ} (hB : ∀ π ∈ S.cls n ℓ, halfVar π ≤ B) :
    Martingale (Mart f ℓ) (Filtration.piLE (X := fun _ : ℕ => Fin L → ℝ)) f.law := by
  have hDi : ∀ m, Integrable (D f ℓ m) f.law := fun m =>
    (memLp_D f ℓ m hB).integrable one_le_two
  refine martingale_of_setIntegral_eq_succ
    (fun K => (measurable_Mart_piLE f ℓ K).stronglyMeasurable)
    (fun K => integrable_finset_sum _ fun m _ => hDi m) fun i s hs => ?_
  have hMi : Integrable (Mart f ℓ i) f.law := integrable_finset_sum _ fun m _ => hDi m
  have hsum : Mart f ℓ (i + 1) = fun ω => Mart f ℓ i ω + D f ℓ i ω := by
    funext ω; simp [Mart, Finset.sum_range_succ]
  rw [hsum, integral_add hMi.integrableOn (hDi i).integrableOn]
  suffices h0 : ∫ ω in s, D f ℓ i ω ∂f.law = 0 by rw [h0, add_zero]
  rw [Filtration.piLE_eq_comap_frestrictLe] at hs
  obtain ⟨s', hs', rfl⟩ := hs
  rw [← integral_indicator ((measurable_frestrictLe i) hs')]
  rw [← integral_ind_D f ℓ i hB hs']
  congr 1
  funext ω
  by_cases h : frestrictLe i ω ∈ s' <;> simp [Set.indicator, h]


section L2

variable (ℓ : Fin L) {B : ℝ} (hB : ∀ π ∈ S.cls n ℓ, halfVar π ≤ B)
include hB

lemma memLp_Mart (K : ℕ) : MemLp (Mart f ℓ K) 2 f.law := by
  have : Mart f ℓ K = ∑ m ∈ Finset.range K, D f ℓ m := by
    funext ω; simp [Mart]
  rw [this]
  exact memLp_finset_sum' _ fun m _ => memLp_D f ℓ m hB

lemma integral_Mart_mul_D (i : ℕ) : ∫ ω, Mart f ℓ i ω * D f ℓ i ω ∂f.law = 0 := by
  have hmart := martingale_Mart f ℓ hB
  have hDi : Integrable (D f ℓ i) f.law := (memLp_D f ℓ i hB).integrable one_le_two
  have hMi : Integrable (Mart f ℓ i) f.law := (memLp_Mart f ℓ hB i).integrable one_le_two
  have hMi1 : Integrable (Mart f ℓ (i + 1)) f.law :=
    (memLp_Mart f ℓ hB (i + 1)).integrable one_le_two
  have hDeq : D f ℓ i = Mart f ℓ (i + 1) - Mart f ℓ i := by
    funext ω; simp [Mart, Finset.sum_range_succ]
  have hce : f.law[D f ℓ i | Filtration.piLE (X := fun _ : ℕ => Fin L → ℝ) i] =ᵐ[f.law] 0 := by
    rw [hDeq]
    filter_upwards [condExp_sub hMi1 hMi (Filtration.piLE (X := fun _ : ℕ => Fin L → ℝ) i),
      hmart.condExp_ae_eq (Nat.le_succ i)] with ω h1 h2
    rw [h1, Pi.sub_apply, h2,
      condExp_of_stronglyMeasurable (Filtration.piLE.le i)
        (measurable_Mart_piLE f ℓ i).stronglyMeasurable hMi]
    simp
  have hprod : Integrable (Mart f ℓ i * D f ℓ i) f.law :=
    (memLp_Mart f ℓ hB i).integrable_mul (memLp_D f ℓ i hB)
  calc ∫ ω, Mart f ℓ i ω * D f ℓ i ω ∂f.law
      = ∫ ω, (f.law[Mart f ℓ i * D f ℓ i | Filtration.piLE (X := fun _ : ℕ => Fin L → ℝ) i]) ω
          ∂f.law := (integral_condExp (Filtration.piLE.le i)).symm
    _ = ∫ ω, (Mart f ℓ i * f.law[D f ℓ i | Filtration.piLE (X := fun _ : ℕ => Fin L → ℝ) i]) ω
          ∂f.law :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left
          (measurable_Mart_piLE f ℓ i).stronglyMeasurable hprod hDi)
    _ = 0 := by
        rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_]
        · simp
        filter_upwards [hce] with ω hω
        simp [hω]

lemma integral_D_sq_le (i : ℕ) : ∫ ω, D f ℓ i ω ^ 2 ∂f.law ≤ 2 * B := by
  have hB0 : 0 ≤ 2 * B := by
    obtain ⟨π, hπ⟩ := S.cls_nonempty n ℓ
    have := hB π hπ
    have : 0 ≤ halfVar π := by
      unfold halfVar; exact mul_nonneg (by norm_num) (integral_nonneg fun x => sq_nonneg _)
    linarith
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _)
    ((measurable_D f ℓ i).pow_const 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB0 (lintegral_D_sq f ℓ i hB)

lemma integral_Mart_sq_le (K : ℕ) : ∫ ω, Mart f ℓ K ω ^ 2 ∂f.law ≤ 2 * B * K := by
  induction K with
  | zero => simp [Mart]
  | succ i ih =>
    have hsq : ∀ ω, Mart f ℓ (i + 1) ω ^ 2 =
        Mart f ℓ i ω ^ 2 + 2 * (Mart f ℓ i ω * D f ℓ i ω) + D f ℓ i ω ^ 2 := by
      intro ω; simp only [Mart, Finset.sum_range_succ]; ring
    have hM2 : Integrable (fun ω => Mart f ℓ i ω ^ 2) f.law :=
      (memLp_Mart f ℓ hB i).integrable_sq
    have hD2 : Integrable (fun ω => D f ℓ i ω ^ 2) f.law := (memLp_D f ℓ i hB).integrable_sq
    have hMD : Integrable (fun ω => Mart f ℓ i ω * D f ℓ i ω) f.law :=
      (memLp_Mart f ℓ hB i).integrable_mul (memLp_D f ℓ i hB)
    simp_rw [hsq]
    have hA : Integrable (fun ω => Mart f ℓ i ω ^ 2 + 2 * (Mart f ℓ i ω * D f ℓ i ω)) f.law :=
      hM2.add (hMD.const_mul 2)
    have hC : Integrable (fun ω => 2 * (Mart f ℓ i ω * D f ℓ i ω)) f.law := hMD.const_mul 2
    rw [integral_add hA hD2, integral_add hM2 hC,
      integral_const_mul, integral_Mart_mul_D f ℓ hB i]
    have := integral_D_sq_le f ℓ hB i
    push_cast
    linarith

end L2


/-! ### Doob's inequality -/

lemma submartingale_abs (ℓ : Fin L) {B : ℝ} (hB : ∀ π ∈ S.cls n ℓ, halfVar π ≤ B) :
    Submartingale (fun m ω => |Mart f ℓ m ω|) (Filtration.piLE (X := fun _ : ℕ => Fin L → ℝ))
      f.law := by
  have hmart := martingale_Mart f ℓ hB
  have h := hmart.submartingale.sup hmart.neg.submartingale
  have heq : (fun m ω => |Mart f ℓ m ω|) = Mart f ℓ ⊔ -Mart f ℓ := by
    funext m ω
    simp [abs_eq_max_neg]
  rw [heq]
  exact h

lemma doob (ℓ : Fin L) {B : ℝ} (hB : ∀ π ∈ S.cls n ℓ, halfVar π ≤ B) (N : ℕ) :
    ∫⁻ ω, ENNReal.ofReal
        (((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun m => |Mart f ℓ m ω|)) ^ 2) ∂f.law ≤ ENNReal.ofReal (4 * (2 * B * N)) := by
  have h := AzumaWeightedSums.IteratedLog.doob_Lp_maximal (submartingale_abs f ℓ hB)
    (fun m ω => abs_nonneg _) N (α := 2) one_lt_two
  have hsq : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ 2 := fun x => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [hsq, sq_abs] at h
  norm_num at h
  refine h.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (memLp_Mart f ℓ hB N).integrable_sq
    (Eventually.of_forall fun ω => sq_nonneg _), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat]
  gcongr
  exact integral_Mart_sq_le f ℓ hB N



/-! ### Fourth moments -/

lemma pow4_bound (h d : ℝ) :
    (h + d) ^ 4 ≤ h ^ 4 + 4 * h ^ 3 * d + 8 * h ^ 2 * d ^ 2 + 3 * d ^ 4 := by
  nlinarith [mul_nonneg (sq_nonneg d) (sq_nonneg (h - d))]

/-- integrability of degree-≤4 polynomials under a class member -/
lemma policy_int4 (m : ℕ) (x : Hist L m) (ℓ : Fin L) :
    Integrable (fun z : ℝ => z ^ 4) (f.policy m x ℓ : Measure ℝ) := by
  obtain ⟨M, hM, h4⟩ := S.moment4
  exact moments hM (h4 n ℓ _ (f.policy_mem m x ℓ))

lemma int_poly (π : ProbabilityMeasure ℝ) (h4 : Integrable (fun z : ℝ => z ^ 4) (π : Measure ℝ))
    (c : ℝ) (k : ℕ) (hk : k ≤ 4) :
    Integrable (fun z : ℝ => (z - c) ^ k) (π : Measure ℝ) := by
  have hb : Integrable (fun z : ℝ => (1 + 8 * |c| ^ 4) + 8 * z ^ 4) (π : Measure ℝ) :=
    (integrable_const _).add (h4.const_mul 8)
  refine hb.mono' ((continuous_id.sub continuous_const).pow k).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have h1 : |z - c| ^ k ≤ 1 + |z - c| ^ 4 := by
    rcases le_or_gt |z - c| 1 with h | h
    · have : |z - c| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) h
      have : 0 ≤ |z - c| ^ 4 := by positivity
      linarith
    · have : |z - c| ^ k ≤ |z - c| ^ 4 := pow_le_pow_right₀ h.le hk
      linarith
  have h2 : |z - c| ^ 4 ≤ 8 * |c| ^ 4 + 8 * z ^ 4 := by
    have hz : z ^ 4 = |z| ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
    rw [hz]
    have ha : |z - c| ≤ |z| + |c| := abs_sub _ _
    have hp : |z - c| ^ 4 ≤ (|z| + |c|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) ha 4
    nlinarith [sq_nonneg (|z| - |c|), sq_nonneg (|z| + |c|), abs_nonneg z, abs_nonneg c,
      mul_nonneg (abs_nonneg z) (abs_nonneg c), sq_nonneg (|z|^2 - |c|^2)]
  linarith

lemma mean_abs_le (π : ProbabilityMeasure ℝ) {M : ℝ}
    (h4 : Integrable (fun z : ℝ => z ^ 4) (π : Measure ℝ))
    (hM : ∫ z, z ^ 4 ∂(π : Measure ℝ) ≤ M) : |mean π| ≤ 1 + M := by
  unfold mean
  have hb : Integrable (fun z : ℝ => 1 + z ^ 4) (π : Measure ℝ) := (integrable_const _).add h4
  calc |∫ z, z ∂(π : Measure ℝ)| ≤ ∫ z, |z| ∂(π : Measure ℝ) := abs_integral_le_integral_abs
    _ ≤ ∫ z, (1 + z ^ 4) ∂(π : Measure ℝ) :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg z) hb
          (Eventually.of_forall fun z => abs_le_one_add_pow4 z)
    _ = 1 + ∫ z, z ^ 4 ∂(π : Measure ℝ) := by
        rw [integral_add (integrable_const _) h4]; simp
    _ ≤ 1 + M := by linarith


lemma inner4_real (π : ProbabilityMeasure ℝ) {M B : ℝ}
    (h4 : Integrable (fun z : ℝ => z ^ 4) (π : Measure ℝ))
    (hM : ∫ z, z ^ 4 ∂(π : Measure ℝ) ≤ M) (hB : halfVar π ≤ B) (h : ℝ) :
    ∫ z, (h + (z - mean π)) ^ 4 ∂(π : Measure ℝ) ≤
      h ^ 4 + 16 * B * h ^ 2 + 3 * (8 * M + 8 * (1 + M) ^ 4) := by
  set c := mean π with hc
  have i1 := int_poly π h4 c 1 (by norm_num)
  have i2 := int_poly π h4 c 2 (by norm_num)
  have i4 := int_poly π h4 c 4 (by norm_num)
  have i4' := int_poly π h4 (c - h) 4 (by norm_num)
  simp only [pow_one] at i1
  have e1 : ∫ z, (z - c) ∂(π : Measure ℝ) = 0 := by
    rw [integral_sub (int_poly π h4 0 1 (by norm_num) |>.congr
      (Eventually.of_forall fun z => by simp)) (integrable_const c)]
    simp [hc, mean]
  have e2 : ∫ z, (z - c) ^ 2 ∂(π : Measure ℝ) = 2 * halfVar π := by
    unfold halfVar; rw [← hc]; ring
  have e4 : ∫ z, (z - c) ^ 4 ∂(π : Measure ℝ) ≤ 8 * M + 8 * (1 + M) ^ 4 := by
    have hcabs : |c| ≤ 1 + M := mean_abs_le π h4 hM
    have hc4 : c ^ 4 ≤ (1 + M) ^ 4 := by
      rw [show c ^ 4 = |c| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
      exact pow_le_pow_left₀ (abs_nonneg _) hcabs 4
    calc ∫ z, (z - c) ^ 4 ∂(π : Measure ℝ) ≤ ∫ z, (8 * c ^ 4 + 8 * z ^ 4) ∂(π : Measure ℝ) := by
          refine integral_mono i4 ((integrable_const _).add (h4.const_mul 8)) fun z => ?_
          nlinarith [sq_nonneg (z ^ 2 - c ^ 2), sq_nonneg (z + c), sq_nonneg (z - c),
            sq_nonneg (z ^ 2 + c ^ 2), mul_nonneg (sq_nonneg (z + c)) (sq_nonneg (z - c))]
      _ = 8 * c ^ 4 + 8 * ∫ z, z ^ 4 ∂(π : Measure ℝ) := by
          rw [integral_add (integrable_const _) (h4.const_mul 8)]; simp [integral_const_mul]
      _ ≤ 8 * M + 8 * (1 + M) ^ 4 := by linarith
  have hB0 : 0 ≤ halfVar π := by
    unfold halfVar; exact mul_nonneg (by norm_num) (integral_nonneg fun x => sq_nonneg _)
  calc ∫ z, (h + (z - c)) ^ 4 ∂(π : Measure ℝ)
      ≤ ∫ z, (h ^ 4 + 4 * h ^ 3 * (z - c) + 8 * h ^ 2 * (z - c) ^ 2 + 3 * (z - c) ^ 4)
          ∂(π : Measure ℝ) := by
        refine integral_mono (i4'.congr (Eventually.of_forall fun z => by dsimp only; ring))
          ((((integrable_const _).add (i1.const_mul _)).add (i2.const_mul _)).add (i4.const_mul _))
          fun z => pow4_bound h (z - c)
    _ = h ^ 4 + 4 * h ^ 3 * ∫ z, (z - c) ∂(π : Measure ℝ)
          + 8 * h ^ 2 * ∫ z, (z - c) ^ 2 ∂(π : Measure ℝ)
          + 3 * ∫ z, (z - c) ^ 4 ∂(π : Measure ℝ) := by
        rw [integral_add (f := fun z => h ^ 4 + 4 * h ^ 3 * (z - c) + 8 * h ^ 2 * (z - c) ^ 2)
          (g := fun z => 3 * (z - c) ^ 4)
          (((integrable_const _).add (i1.const_mul _)).add (i2.const_mul _))
          (i4.const_mul _), integral_add (f := fun z => h ^ 4 + 4 * h ^ 3 * (z - c))
          (g := fun z => 8 * h ^ 2 * (z - c) ^ 2) ((integrable_const _).add (i1.const_mul _))
          (i2.const_mul _), integral_add (f := fun z => h ^ 4) (g := fun z => 4 * h ^ 3 * (z - c))
          (integrable_const _) (i1.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
        simp
    _ ≤ h ^ 4 + 16 * B * h ^ 2 + 3 * (8 * M + 8 * (1 + M) ^ 4) := by
        rw [e1, e2]
        have : 8 * h ^ 2 * (2 * halfVar π) ≤ 16 * B * h ^ 2 := by
          nlinarith [sq_nonneg h]
        linarith

lemma inner2_real (π : ProbabilityMeasure ℝ)
    (h4 : Integrable (fun z : ℝ => z ^ 4) (π : Measure ℝ)) (h : ℝ) :
    ∫ z, (h + (z - mean π)) ^ 2 ∂(π : Measure ℝ) = h ^ 2 + 2 * halfVar π := by
  set c := mean π with hc
  have i1 := int_poly π h4 c 1 (by norm_num)
  have i2 := int_poly π h4 c 2 (by norm_num)
  simp only [pow_one] at i1
  have e1 : ∫ z, (z - c) ∂(π : Measure ℝ) = 0 := by
    rw [integral_sub (int_poly π h4 0 1 (by norm_num) |>.congr
      (Eventually.of_forall fun z => by simp)) (integrable_const c)]
    simp [hc, mean]
  have e2 : ∫ z, (z - c) ^ 2 ∂(π : Measure ℝ) = 2 * halfVar π := by
    unfold halfVar; rw [← hc]; ring
  calc ∫ z, (h + (z - c)) ^ 2 ∂(π : Measure ℝ)
      = ∫ z, (h ^ 2 + 2 * h * (z - c) + (z - c) ^ 2) ∂(π : Measure ℝ) := by
        congr 1; funext z; ring
    _ = h ^ 2 + 2 * h * ∫ z, (z - c) ∂(π : Measure ℝ) + ∫ z, (z - c) ^ 2 ∂(π : Measure ℝ) := by
        rw [integral_add (f := fun z => h ^ 2 + 2 * h * (z - c)) (g := fun z => (z - c) ^ 2)
          ((integrable_const _).add (i1.const_mul _)) i2,
          integral_add (f := fun z => h ^ 2) (g := fun z => 2 * h * (z - c))
          (integrable_const _) (i1.const_mul _), integral_const_mul]
        simp
    _ = h ^ 2 + 2 * halfVar π := by rw [e1, e2]; ring


section Step

variable (ℓ : Fin L) {B M : ℝ} (hB : ∀ π ∈ S.cls n ℓ, halfVar π ≤ B)
  (hM : ∀ π ∈ S.cls n ℓ, ∫ z, z ^ 4 ∂(π : Measure ℝ) ≤ M)

include hB hM in
lemma step4 (m : ℕ) {g : Hist L m → ℝ} (hg : Measurable g) :
    ∫⁻ ω, ENNReal.ofReal ((g (frestrictLe m ω) + D f ℓ m ω) ^ 4) ∂f.law ≤
      ∫⁻ ω, ENNReal.ofReal (g (frestrictLe m ω) ^ 4 + 16 * B * g (frestrictLe m ω) ^ 2
        + 3 * (8 * M + 8 * (1 + M) ^ 4)) ∂f.law := by
  have hF : Measurable (fun p : Hist L m × (Fin L → ℝ) =>
      ENNReal.ofReal ((g p.1 + (p.2 ℓ - mean (f.policy m p.1 ℓ))) ^ 4)) :=
    ENNReal.measurable_ofReal.comp (((hg.comp measurable_fst).add
      (((measurable_pi_apply ℓ).comp measurable_snd).sub
        ((measurable_mean f m ℓ).comp measurable_fst))).pow_const 4)
  have := lintegral_joint f m hF
  simp only at this
  unfold D
  rw [this]
  have hG : Measurable (fun x : Hist L m => ENNReal.ofReal (g x ^ 4 + 16 * B * g x ^ 2
        + 3 * (8 * M + 8 * (1 + M) ^ 4))) := by
    apply ENNReal.measurable_ofReal.comp; fun_prop
  rw [← lintegral_map (f := fun x : Hist L m => ENNReal.ofReal (g x ^ 4 + 16 * B * g x ^ 2
        + 3 * (8 * M + 8 * (1 + M) ^ 4))) hG (measurable_frestrictLe m)]
  refine lintegral_mono fun x => ?_
  set π := f.policy m x ℓ
  have h4 := policy_int4 f m x ℓ
  rw [klintegral f m x ℓ (φ := fun z => ENNReal.ofReal ((g x + (z - mean π)) ^ 4))
    (ENNReal.measurable_ofReal.comp ((measurable_const.add
      (measurable_id.sub measurable_const)).pow_const 4))]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((int_poly π h4 (mean π - g x) 4 (by norm_num)).congr
      (Eventually.of_forall fun z => by dsimp only; ring))
    (Eventually.of_forall fun z => by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (inner4_real π h4 (hM π (f.policy_mem m x ℓ)) (hB π (f.policy_mem m x ℓ)) (g x))

include hB in
lemma step2 (m : ℕ) {g : Hist L m → ℝ} (hg : Measurable g) :
    ∫⁻ ω, ENNReal.ofReal ((g (frestrictLe m ω) + D f ℓ m ω) ^ 2) ∂f.law ≤
      ∫⁻ ω, ENNReal.ofReal (g (frestrictLe m ω) ^ 2 + 2 * B) ∂f.law := by
  have hF : Measurable (fun p : Hist L m × (Fin L → ℝ) =>
      ENNReal.ofReal ((g p.1 + (p.2 ℓ - mean (f.policy m p.1 ℓ))) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (((hg.comp measurable_fst).add
      (((measurable_pi_apply ℓ).comp measurable_snd).sub
        ((measurable_mean f m ℓ).comp measurable_fst))).pow_const 2)
  have := lintegral_joint f m hF
  simp only at this
  unfold D
  rw [this]
  have hG : Measurable (fun x : Hist L m => ENNReal.ofReal (g x ^ 2 + 2 * B)) := by
    apply ENNReal.measurable_ofReal.comp; fun_prop
  rw [← lintegral_map (f := fun x : Hist L m => ENNReal.ofReal (g x ^ 2 + 2 * B)) hG
    (measurable_frestrictLe m)]
  refine lintegral_mono fun x => ?_
  set π := f.policy m x ℓ
  have h4 := policy_int4 f m x ℓ
  rw [klintegral f m x ℓ (φ := fun z => ENNReal.ofReal ((g x + (z - mean π)) ^ 2))
    (ENNReal.measurable_ofReal.comp ((measurable_const.add
      (measurable_id.sub measurable_const)).pow_const 2))]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((int_poly π h4 (mean π - g x) 2 (by norm_num)).congr
      (Eventually.of_forall fun z => by dsimp only; ring))
    (Eventually.of_forall fun z => by positivity), inner2_real π h4 (g x)]
  exact ENNReal.ofReal_le_ofReal (by linarith [hB π (f.policy_mem m x ℓ)])

end Step


/-! ### Increments of the centered sums -/

/-- the increment `Σ_{s ≤ i < s+k} J̄_{i+1}` -/
noncomputable def Tinc (ℓ : Fin L) (s k : ℕ) (ω : Ω L) : ℝ := Mart f ℓ (s + k) ω - Mart f ℓ s ω

lemma Tinc_zero (ℓ : Fin L) (s : ℕ) : Tinc f ℓ s 0 = 0 := by
  funext ω; simp [Tinc]

lemma Tinc_succ (ℓ : Fin L) (s k : ℕ) (ω : Ω L) :
    Tinc f ℓ s (k + 1) ω = Tinc f ℓ s k ω + D f ℓ (s + k) ω := by
  simp only [Tinc, Mart, ← add_assoc, Finset.sum_range_succ]; ring

lemma measurable_Tinc_piLE (ℓ : Fin L) (s k : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ => Fin L → ℝ) (s + k)] (Tinc f ℓ s k) := by
  unfold Tinc
  exact (measurable_Mart_piLE f ℓ (s + k)).sub
    ((measurable_Mart_piLE f ℓ s).mono (Filtration.piLE.mono (by omega)) le_rfl)

lemma Tinc_factor (ℓ : Fin L) (s k : ℕ) :
    ∃ g : Hist L (s + k) → ℝ, Measurable g ∧ Tinc f ℓ s k = g ∘ frestrictLe (s + k) := by
  have h := measurable_Tinc_piLE f ℓ s k
  rw [Filtration.piLE_eq_comap_frestrictLe] at h
  exact h.exists_eq_measurable_comp

lemma measurable_Tinc (ℓ : Fin L) (s k : ℕ) : Measurable (Tinc f ℓ s k) :=
  (measurable_Tinc_piLE f ℓ s k).mono (Filtration.piLE.le _) le_rfl

section Mom

variable (ℓ : Fin L) {B M : ℝ} (hB : ∀ π ∈ S.cls n ℓ, halfVar π ≤ B)
  (hM : ∀ π ∈ S.cls n ℓ, ∫ z, z ^ 4 ∂(π : Measure ℝ) ≤ M)

include hB in
lemma B_nonneg : 0 ≤ B := by
  obtain ⟨π, hπ⟩ := S.cls_nonempty n ℓ
  have := hB π hπ
  have : 0 ≤ halfVar π := by
    unfold halfVar; exact mul_nonneg (by norm_num) (integral_nonneg fun x => sq_nonneg _)
  linarith

include hB in
lemma mom2 (s k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Tinc f ℓ s k ω ^ 2) ∂f.law ≤ ENNReal.ofReal (2 * B * k) := by
  have hB0 := B_nonneg ℓ hB
  induction k with
  | zero => simp [Tinc_zero]
  | succ k ih =>
    obtain ⟨g, hg, hT⟩ := Tinc_factor f ℓ s k
    have hrw : ∀ ω, Tinc f ℓ s (k + 1) ω = g (frestrictLe (s + k) ω) + D f ℓ (s + k) ω := by
      intro ω; rw [Tinc_succ, hT]; rfl
    simp_rw [hrw]
    refine (step2 f ℓ hB (s + k) hg).trans ?_
    have hgT : ∀ ω, g (frestrictLe (s + k) ω) = Tinc f ℓ s k ω := fun ω => by rw [hT]; rfl
    simp_rw [hgT]
    calc ∫⁻ ω, ENNReal.ofReal (Tinc f ℓ s k ω ^ 2 + 2 * B) ∂f.law
        = ∫⁻ ω, (ENNReal.ofReal (Tinc f ℓ s k ω ^ 2) + ENNReal.ofReal (2 * B)) ∂f.law := by
          congr 1; funext ω; rw [ENNReal.ofReal_add (sq_nonneg _) (by linarith)]
      _ = ∫⁻ ω, ENNReal.ofReal (Tinc f ℓ s k ω ^ 2) ∂f.law + ENNReal.ofReal (2 * B) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const]; simp
      _ ≤ ENNReal.ofReal (2 * B * k) + ENNReal.ofReal (2 * B) := by gcongr
      _ = ENNReal.ofReal (2 * B * ((k + 1 : ℕ) : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by linarith)]; push_cast; ring_nf

include hB hM in
lemma mom4 (s k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Tinc f ℓ s k ω ^ 4) ∂f.law ≤
      ENNReal.ofReal (16 * B ^ 2 * k ^ 2 + 3 * (8 * M + 8 * (1 + M) ^ 4) * k) := by
  have hB0 := B_nonneg ℓ hB
  have hM0 : 0 ≤ M := by
    obtain ⟨π, hπ⟩ := S.cls_nonempty n ℓ
    have := hM π hπ
    have : 0 ≤ ∫ z, z ^ 4 ∂(π : Measure ℝ) := integral_nonneg fun z => by positivity
    linarith
  set C := 3 * (8 * M + 8 * (1 + M) ^ 4) with hC
  have hC0 : 0 ≤ C := by positivity
  induction k with
  | zero => simp [Tinc_zero]
  | succ k ih =>
    obtain ⟨g, hg, hT⟩ := Tinc_factor f ℓ s k
    have hrw : ∀ ω, Tinc f ℓ s (k + 1) ω = g (frestrictLe (s + k) ω) + D f ℓ (s + k) ω := by
      intro ω; rw [Tinc_succ, hT]; rfl
    simp_rw [hrw]
    refine (step4 f ℓ hB hM (s + k) hg).trans ?_
    have hgT : ∀ ω, g (frestrictLe (s + k) ω) = Tinc f ℓ s k ω := fun ω => by rw [hT]; rfl
    simp_rw [hgT]
    have hm4 : Measurable (fun ω => ENNReal.ofReal (Tinc f ℓ s k ω ^ 4)) :=
      ENNReal.measurable_ofReal.comp ((measurable_Tinc f ℓ s k).pow_const 4)
    have hm2 : Measurable (fun ω => ENNReal.ofReal (Tinc f ℓ s k ω ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((measurable_Tinc f ℓ s k).pow_const 2)
    have h2 := mom2 f ℓ hB s k
    calc ∫⁻ ω, ENNReal.ofReal (Tinc f ℓ s k ω ^ 4 + 16 * B * Tinc f ℓ s k ω ^ 2 + C) ∂f.law
        = ∫⁻ ω, (ENNReal.ofReal (Tinc f ℓ s k ω ^ 4) +
            ENNReal.ofReal (16 * B) * ENNReal.ofReal (Tinc f ℓ s k ω ^ 2) + ENNReal.ofReal C)
            ∂f.law := by
          congr 1; funext ω
          rw [ENNReal.ofReal_add (by positivity) hC0, ENNReal.ofReal_add (by positivity)
            (by positivity), ENNReal.ofReal_mul (by positivity)]
      _ = ∫⁻ ω, ENNReal.ofReal (Tinc f ℓ s k ω ^ 4) ∂f.law +
            ENNReal.ofReal (16 * B) * ∫⁻ ω, ENNReal.ofReal (Tinc f ℓ s k ω ^ 2) ∂f.law
            + ENNReal.ofReal C := by
          rw [lintegral_add_right _ measurable_const, lintegral_add_left hm4,
            lintegral_const_mul _ hm2, lintegral_const]; simp
      _ ≤ ENNReal.ofReal (16 * B ^ 2 * k ^ 2 + C * k) +
            ENNReal.ofReal (16 * B) * ENNReal.ofReal (2 * B * k) + ENNReal.ofReal C := by
          gcongr
      _ = ENNReal.ofReal (16 * B ^ 2 * k ^ 2 + C * k + 16 * B * (2 * B * k) + C) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ENNReal.ofReal_add (by positivity) hC0]
      _ ≤ ENNReal.ofReal (16 * B ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 + C * ((k + 1 : ℕ) : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          push_cast
          nlinarith [sq_nonneg B]

end Mom


/-! ### Doob's `L⁴` inequality for the increments -/

/-- the shifted filtration `𝓕_{s+k}` -/
def shiftF (s : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (Ω L)) where
  seq k := Filtration.piLE (X := fun _ : ℕ => Fin L → ℝ) (s + k)
  mono' _ _ h := Filtration.piLE.mono (by omega)
  le' _ := Filtration.piLE.le _

lemma martingale_Tinc (ℓ : Fin L) {B : ℝ} (hB : ∀ π ∈ S.cls n ℓ, halfVar π ≤ B) (s : ℕ) :
    Martingale (Tinc f ℓ s) (shiftF s) f.law := by
  have hmart := martingale_Mart f ℓ hB
  have hMi : ∀ K, Integrable (Mart f ℓ K) f.law := fun K =>
    (memLp_Mart f ℓ hB K).integrable one_le_two
  refine ⟨fun k => (measurable_Tinc_piLE f ℓ s k).stronglyMeasurable, fun i j hij => ?_⟩
  show f.law[Mart f ℓ (s + j) - Mart f ℓ s | Filtration.piLE (s + i)] =ᵐ[f.law]
    Mart f ℓ (s + i) - Mart f ℓ s
  filter_upwards [condExp_sub (hMi (s + j)) (hMi s) (Filtration.piLE (X := fun _ : ℕ => Fin L → ℝ) (s + i)),
    hmart.condExp_ae_eq (show s + i ≤ s + j by omega)] with ω h1 h2
  rw [h1, Pi.sub_apply, h2, condExp_of_stronglyMeasurable (Filtration.piLE.le _)
    ((measurable_Mart_piLE f ℓ s).mono (Filtration.piLE.mono (by omega)) le_rfl).stronglyMeasurable
    (hMi s)]
  rfl

lemma doob4 (ℓ : Fin L) {B M : ℝ} (hB : ∀ π ∈ S.cls n ℓ, halfVar π ≤ B)
    (hM : ∀ π ∈ S.cls n ℓ, ∫ z, z ^ 4 ∂(π : Measure ℝ) ≤ M) (s K : ℕ) :
    ∫⁻ ω, ENNReal.ofReal
        (((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
          (fun m => |Tinc f ℓ s m ω|)) ^ 4) ∂f.law ≤
      ENNReal.ofReal (4 * (16 * B ^ 2 * K ^ 2 + 3 * (8 * M + 8 * (1 + M) ^ 4) * K)) := by
  have hmart := martingale_Tinc f ℓ hB s
  have hsub : Submartingale (fun m ω => |Tinc f ℓ s m ω|) (shiftF s) f.law := by
    have h := hmart.submartingale.sup hmart.neg.submartingale
    have heq : (fun m ω => |Tinc f ℓ s m ω|) = Tinc f ℓ s ⊔ -Tinc f ℓ s := by
      funext m ω; simp [abs_eq_max_neg]
    rw [heq]; exact h
  have h := AzumaWeightedSums.IteratedLog.doob_Lp_maximal hsub (fun m ω => abs_nonneg _) K
    (α := 4) (by norm_num)
  have hpow : ∀ x : ℝ, x ^ (4 : ℝ) = x ^ 4 := fun x => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [hpow] at h
  have habs : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x => by
    rw [pow_abs, abs_of_nonneg (by positivity)]
  simp only [habs] at h
  refine h.trans ?_
  have hM0 : 0 ≤ M := by
    obtain ⟨π, hπ⟩ := S.cls_nonempty n ℓ
    have := hM π hπ
    have : 0 ≤ ∫ z, z ^ 4 ∂(π : Measure ℝ) := integral_nonneg fun z => by positivity
    linarith
  have hB0 := B_nonneg ℓ hB
  rw [ENNReal.ofReal_mul (by norm_num)]
  gcongr
  · norm_num
  · exact mom4 f ℓ hB hM s K


end HighUncertHT.Game.L4m

open HighUncertHT.Game HighUncertHT.Game.L4m in
theorem solution {L : ℕ} (S : Setting L) :
    ∃ c : ℝ, ∀ (n : ℕ) (f : AdversaryControl S n) (ℓ : Fin L) (s K : ℕ),
      ∫⁻ ω, ENNReal.ofReal (((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        (fun m => |∑ i ∈ Finset.Ico s (s + m),
          ((f.ctrlPath ω i).2 ℓ - mean ((f.ctrlPath ω i).1 ℓ))|)) ^ 4) ∂(f.law)
        ≤ ENNReal.ofReal (c * ((K : ℝ) + 1) ^ 2) := by
  obtain ⟨B0, hB0⟩ := Kn_bounded S
  set B := max B0 0
  have hB : ∀ n ℓ, ∀ π ∈ S.cls n ℓ, halfVar π ≤ B := fun n ℓ π hπ =>
    ((le_abs_self _).trans (hB0 n ℓ (drift π (S.μ ℓ) n, halfVar π) ⟨π, hπ, rfl⟩).2).trans
      (le_max_left _ _)
  have hBnn : 0 ≤ B := le_max_right _ _
  obtain ⟨M, hMtop, hM4⟩ := S.moment4
  set M' := M.toReal
  have hM : ∀ n ℓ, ∀ π ∈ S.cls n ℓ, ∫ z, z ^ 4 ∂(π : Measure ℝ) ≤ M' := fun n ℓ π hπ => by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => by positivity)
      (continuous_pow 4).aestronglyMeasurable]
    exact ENNReal.toReal_mono hMtop (hM4 n ℓ π hπ)
  have hM0 : 0 ≤ M' := ENNReal.toReal_nonneg
  set C := 3 * (8 * M' + 8 * (1 + M') ^ 4)
  have hC0 : 0 ≤ C := by positivity
  refine ⟨4 * (16 * B ^ 2 + C), fun n f ℓ s K => ?_⟩
  have heq : ∀ ω, (fun m => |∑ i ∈ Finset.Ico s (s + m),
      ((f.ctrlPath ω i).2 ℓ - mean ((f.ctrlPath ω i).1 ℓ))|) = fun m => |Tinc f ℓ s m ω| := by
    intro ω; funext m
    rw [Finset.sum_Ico_eq_sub _ (by omega)]
    rfl
  simp_rw [heq]
  refine (doob4 f ℓ (hB n ℓ) (hM n ℓ) s K).trans (ENNReal.ofReal_le_ofReal ?_)
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith [sq_nonneg B, mul_nonneg hC0 hK, mul_nonneg (sq_nonneg B) hK]
