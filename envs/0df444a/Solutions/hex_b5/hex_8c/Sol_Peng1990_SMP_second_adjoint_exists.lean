-- Prove2me | solution 1 for Peng1990.SMP.second_adjoint_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:30:48.819447+00:00
-- url     : https://prove2.me/submissions/c1b74750-c557-4fd3-8bb6-ef894ef22fcc

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_5b.hex_2a.Thm_Peng1990_SMP_ito_add_B
import Theorems.hex_33.hex_22.Thm_Peng1990_SMP_ito_smul
import Theorems.hex_b4.hex_e6.Thm_Peng1990_SMP_linear_bsde_exists

section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix

namespace Peng1990.SMP

namespace Adj

section AdjCalc

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem d2_add {f g : E → F} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y + g y)) x = fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
  have h1 : fderiv ℝ (fun y => f y + g y) = fun y => fderiv ℝ f y + fderiv ℝ g y := by
    funext y
    exact fderiv_fun_add (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y)
  rw [h1]
  exact fderiv_fun_add (((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x)
    (((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x)

theorem d2_sum {ι : Type*} (s : Finset ι) {f : ι → E → F} (hf : ∀ i, ContDiff ℝ 2 (f i)) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => ∑ i ∈ s, f i y)) x = ∑ i ∈ s, fderiv ℝ (fderiv ℝ (f i)) x := by
  have h1 : fderiv ℝ (fun y => ∑ i ∈ s, f i y) = fun y => ∑ i ∈ s, fderiv ℝ (f i) y := by
    funext y
    exact fderiv_fun_sum (fun i _ => (hf i).differentiable (by norm_num) y)
  rw [h1]
  exact fderiv_fun_sum (fun i _ => (((hf i).fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num)) x)

theorem d2_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F}
    (hf : ContDiff ℝ 2 f) (L : F →L[ℝ] G) (x a b : E) :
    fderiv ℝ (fderiv ℝ (fun y => L (f y))) x a b = L (fderiv ℝ (fderiv ℝ f) x a b) := by
  have h1 : fderiv ℝ (fun y => L (f y)) =
      fun y => ContinuousLinearMap.compL ℝ E F G L (fderiv ℝ f y) := by
    funext y
    rw [ContinuousLinearMap.compL_apply]
    exact (L.hasFDerivAt.comp y ((hf.differentiable (by norm_num) y).hasFDerivAt)).fderiv
  rw [h1]
  have hd := (((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x)
  have h2 := ((ContinuousLinearMap.compL ℝ E F G L).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  simp only [Function.comp_def] at h2
  rw [h2]
  simp

noncomputable def dotL {n : ℕ} (p : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, p i • ContinuousLinearMap.proj i

theorem dotL_apply {n : ℕ} (p w : Fin n → ℝ) : dotL p w = p ⬝ᵥ w := by
  simp [dotL, dotProduct]

end AdjCalc

section AdjMeas

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}

theorem prog_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {Z : ℝ≥0 → Ω → X}
    (hZ : IsStronglyProgressive 𝓕 Z) {F : X → Y} (hF : Continuous F) :
    IsStronglyProgressive 𝓕 (fun s ω => F (Z s ω)) := fun i => hF.comp_stronglyMeasurable (hZ i)

theorem prog_pair {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {Z : ℝ≥0 → Ω → X}
    {W : ℝ≥0 → Ω → Y} (hZ : IsStronglyProgressive 𝓕 Z) (hW : IsStronglyProgressive 𝓕 W) :
    IsStronglyProgressive 𝓕 (fun s ω => (Z s ω, W s ω)) := fun i => (hZ i).prodMk (hW i)

theorem prog_joint {E : Type*} [TopologicalSpace E] {φ : ℝ≥0 → Ω → E}
    (hφ : IsStronglyProgressive 𝓕 φ) (T : ℝ≥0) :
    StronglyMeasurable (fun q : ℝ × Ω => φ (min q.1.toNNReal T) q.2) := by
  have hm : @Measurable (ℝ × Ω) (Set.Iic T × Ω) _ (Subtype.instMeasurableSpace.prod (𝓕 T))
      (fun q => ((⟨min q.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T), q.2)) := by
    refine @Measurable.prodMk _ _ _ _ Subtype.instMeasurableSpace (𝓕 T) _ _ ?_ ?_
    · exact (measurable_fst.real_toNNReal.min measurable_const).subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le T)
  exact (hφ T).comp_measurable hm

theorem min_toNNReal_eq {T : ℝ≥0} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) : min s.toNNReal T = s.toNNReal :=
  min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)

theorem prog_inner_meas {E : Type*} [NormedAddCommGroup E] {φ : ℝ≥0 → Ω → E}
    (hφ : IsStronglyProgressive 𝓕 φ) (T : ℝ≥0) (m : ℕ) :
    Measurable (fun ω => ∫⁻ s in Set.Icc (0 : ℝ) T, ‖φ s.toNNReal ω‖ₑ ^ m) ∧
      ∀ ω, AEMeasurable (fun s : ℝ => ‖φ s.toNNReal ω‖ₑ ^ m) (volume.restrict (Set.Icc (0 : ℝ) T)) := by
  have hg := prog_joint hφ T
  have hgm : Measurable (fun q : ℝ × Ω => ‖φ (min q.1.toNNReal T) q.2‖ₑ ^ m) :=
    (hg.enorm).pow_const m
  constructor
  · have h1 : Measurable (fun ω => ∫⁻ s in Set.Icc (0 : ℝ) T, ‖φ (min s.toNNReal T) ω‖ₑ ^ m) := by
      have := (hgm.comp measurable_swap).lintegral_prod_right' (ν := volume.restrict (Set.Icc (0:ℝ) T))
      exact this
    have h2 : (fun ω => ∫⁻ s in Set.Icc (0 : ℝ) T, ‖φ (min s.toNNReal T) ω‖ₑ ^ m) =
        (fun ω => ∫⁻ s in Set.Icc (0 : ℝ) T, ‖φ s.toNNReal ω‖ₑ ^ m) := by
      funext ω
      exact setLIntegral_congr_fun measurableSet_Icc (fun s hs => by simp only [min_toNNReal_eq hs])
    rwa [h2] at h1
  · intro ω
    have h1 : Measurable (fun s : ℝ => ‖φ (min s.toNNReal T) ω‖ₑ ^ m) :=
      hgm.comp (measurable_id.prodMk measurable_const)
    refine h1.aemeasurable.congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun s hs => by simp only [min_toNNReal_eq hs]

variable {P : Measure Ω} {T : ℝ≥0}

theorem ennreal_add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  calc (a + b) ^ 2 ≤ (2 * max a b) ^ 2 := pow_le_pow_left₀ zero_le
          (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)) 2
    _ = 4 * (max a b) ^ 2 := by ring
    _ ≤ 4 * (a ^ 2 + b ^ 2) := by
          gcongr
          rcases le_total a b with h | h
          · simp [max_eq_right h]
          · simp [max_eq_left h]

theorem L2F_mono {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {z : ℝ≥0 → Ω → E} {W : ℝ≥0 → Ω → F} (hz : IsStronglyProgressive 𝓕 z) (hW : L2F 𝓕 P T W)
    (h : ∀ s ω, ‖z s ω‖ ≤ ‖W s ω‖) : L2F 𝓕 P T z := by
  refine ⟨hz, lt_of_le_of_lt ?_ hW.2⟩
  refine lintegral_mono fun ω => lintegral_mono fun s => ?_
  exact pow_le_pow_left₀ zero_le (enorm_le_iff_norm_le.mpr (h _ _)) 2

theorem L2F_add {E : Type*} [NormedAddCommGroup E] {z w : ℝ≥0 → Ω → E}
    (hz : L2F 𝓕 P T z) (hw : L2F 𝓕 P T w) : L2F 𝓕 P T (fun s ω => z s ω + w s ω) := by
  refine ⟨fun i => (hz.1 i).add (hw.1 i), ?_⟩
  have hb : ∀ ω (s : ℝ≥0), ‖z s ω + w s ω‖ₑ ^ 2 ≤ 4 * (‖z s ω‖ₑ ^ 2 + ‖w s ω‖ₑ ^ 2) := fun ω s =>
    (pow_le_pow_left₀ zero_le (enorm_add_le _ _) 2).trans (ennreal_add_sq_le _ _)
  refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun s => hb ω s.toNNReal) ?_
  have hzm := prog_inner_meas hz.1 T 2
  have hwm := prog_inner_meas hw.1 T 2
  have e1 : ∀ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, 4 * (‖z s.toNNReal ω‖ₑ ^ 2 + ‖w s.toNNReal ω‖ₑ ^ 2) =
      4 * ((∫⁻ s in Set.Icc (0 : ℝ) T, ‖z s.toNNReal ω‖ₑ ^ 2)
        + ∫⁻ s in Set.Icc (0 : ℝ) T, ‖w s.toNNReal ω‖ₑ ^ 2) := by
    intro ω
    rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left' (hzm.2 ω)]
  simp_rw [e1]
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left' hzm.1.aemeasurable]
  exact ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨hz.2, hw.2⟩)

theorem L2F_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : ℝ≥0 → Ω → E}
    (hz : L2F 𝓕 P T z) (c : ℝ) : L2F 𝓕 P T (fun s ω => c • z s ω) := by
  refine ⟨fun i => (hz.1 i).const_smul c, ?_⟩
  simp_rw [enorm_smul, mul_pow]
  rw [show (fun ω => ∫⁻ s in Set.Icc (0 : ℝ) T, ‖c‖ₑ ^ 2 * ‖z s.toNNReal ω‖ₑ ^ 2) =
    fun ω => ‖c‖ₑ ^ 2 * ∫⁻ s in Set.Icc (0 : ℝ) T, ‖z s.toNNReal ω‖ₑ ^ 2 from
    funext fun ω => lintegral_const_mul' _ _ (by simp)]
  rw [lintegral_const_mul' _ _ (by simp)]
  exact ENNReal.mul_lt_top (by simp) hz.2

theorem L2F_const [IsFiniteMeasure P] {E : Type*} [NormedAddCommGroup E] (c : E) :
    L2F 𝓕 P T (fun _ _ => c) := by
  refine ⟨isStronglyProgressive_const 𝓕 c, ?_⟩
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp)) (measure_lt_top _ _)

theorem L2F_norm {E : Type*} [NormedAddCommGroup E] {z : ℝ≥0 → Ω → E} (hz : L2F 𝓕 P T z) :
    L2F 𝓕 P T (fun s ω => ‖z s ω‖) :=
  L2F_mono (prog_comp hz.1 continuous_norm) hz (fun s ω => by simp)

theorem L2F_of_momBdd [IsFiniteMeasure P] {E : Type*} [NormedAddCommGroup E] {x : ℝ≥0 → Ω → E}
    (hx : IsStronglyProgressive 𝓕 x) (hm : MomBdd P T 2 x) : L2F 𝓕 P T x := by
  refine ⟨hx, ?_⟩
  have hg := prog_joint hx T
  have hgm : Measurable (fun q : ℝ × Ω => ‖x (min q.1.toNNReal T) q.2‖ₑ ^ 2) :=
    (hg.enorm).pow_const 2
  have e1 : ∀ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖x s.toNNReal ω‖ₑ ^ 2 =
      ∫⁻ s in Set.Icc (0 : ℝ) T, ‖x (min s.toNNReal T) ω‖ₑ ^ 2 := fun ω =>
    setLIntegral_congr_fun measurableSet_Icc (fun s hs => by simp only [min_toNNReal_eq hs])
  simp_rw [e1]
  rw [lintegral_lintegral_swap (f := fun ω (s : ℝ) => ‖x (min s.toNNReal T) ω‖ₑ ^ 2)
    ((hgm.comp measurable_swap).aemeasurable)]
  set M := ⨆ t ≤ T, ∫⁻ ω, ‖x t ω‖ₑ ^ 2 ∂P
  calc ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ ω, ‖x (min s.toNNReal T) ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ s in Set.Icc (0 : ℝ) T, M := by
        refine setLIntegral_mono measurable_const fun s hs => ?_
        exact le_iSup₂ (f := fun t (_ : t ≤ T) => ∫⁻ ω, ‖x t ω‖ₑ ^ 2 ∂P) _ (min_le_right _ _)
    _ < ⊤ := by
        rw [setLIntegral_const, Real.volume_Icc]
        exact ENNReal.mul_lt_top hm (by simp)

end AdjMeas

section AdjMain

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}

theorem L2F_finsum [IsFiniteMeasure P] {ι : Type*} (s : Finset ι) {E : Type*}
    [NormedAddCommGroup E] {z : ι → ℝ≥0 → Ω → E} (hz : ∀ i, L2F 𝓕 P T (z i)) :
    L2F 𝓕 P T (fun s' ω => ∑ i ∈ s, z i s' ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L2F_const (𝓕 := 𝓕) (P := P) (T := T) (0 : E))
  | insert a s ha ih => simpa [Finset.sum_insert ha] using L2F_add (hz a) ih

theorem abs_dot_le {n : ℕ} (p w : Fin n → ℝ) : |p ⬝ᵥ w| ≤ n * (‖p‖ * ‖w‖) := by
  unfold dotProduct
  calc |∑ i, p i * w i| ≤ ∑ i, |p i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖p‖ * ‖w‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (by simpa using norm_le_pi_norm p i) (by simpa using norm_le_pi_norm w i)
          (abs_nonneg _) (norm_nonneg _)
    _ = n * (‖p‖ * ‖w‖) := by simp

theorem norm_single_le {n : ℕ} (j : Fin n) : ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    by_cases h : i = j
    · subst h; simp
    · simp [Pi.single_apply, h]

theorem clm_entry_le {n m : ℕ} (L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) (i : Fin m) (j : Fin n) :
    |L (Pi.single j 1) i| ≤ ‖L‖ :=
  calc |L (Pi.single j 1) i| ≤ ‖L (Pi.single j 1)‖ := by
        simpa using norm_le_pi_norm (L (Pi.single j 1)) i
    _ ≤ ‖L‖ * ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ := L.le_opNorm _
    _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left (norm_single_le j) (norm_nonneg _)
    _ = ‖L‖ := mul_one _

theorem clm1_entry_le {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (j : Fin n) :
    |L (Pi.single j 1)| ≤ ‖L‖ :=
  calc |L (Pi.single j 1)| = ‖L (Pi.single j 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖L‖ * ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ := L.le_opNorm _
    _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left (norm_single_le j) (norm_nonneg _)
    _ = ‖L‖ := mul_one _

theorem clm2_le {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] F) (a b : Fin n) :
    ‖L (Pi.single a 1) (Pi.single b 1)‖ ≤ ‖L‖ :=
  calc _ ≤ ‖L‖ * ‖(Pi.single a (1 : ℝ) : Fin n → ℝ)‖ * ‖(Pi.single b (1 : ℝ) : Fin n → ℝ)‖ :=
        L.le_opNorm₂ _ _
    _ ≤ ‖L‖ * 1 * 1 := by
        gcongr
        · exact norm_single_le _
        · exact norm_single_le _
    _ = ‖L‖ := by ring

theorem mul_entry_le {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ} {α β : ℝ}
    (hM : ∀ i j, |M i j| ≤ α) (hN : ∀ i j, |N i j| ≤ β) (a b : Fin n) :
    |(M * N) a b| ≤ n * (α * β) := by
  rw [Matrix.mul_apply]
  calc |∑ c, M a c * N c b| ≤ ∑ c, |M a c * N c b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Fin n, α * β := Finset.sum_le_sum fun c _ => by
        rw [abs_mul]
        exact mul_le_mul (hM a c) (hN c b) (abs_nonneg _) ((abs_nonneg _).trans (hM a c))
    _ = n * (α * β) := by simp

theorem entriesMat_add {n : ℕ} (z w : Fin n × Fin n → ℝ) :
    entriesMat (z + w) = entriesMat z + entriesMat w := by
  ext i j; simp [entriesMat]

theorem entriesMat_smul {n : ℕ} (c : ℝ) (z : Fin n × Fin n → ℝ) :
    entriesMat (c • z) = c • entriesMat z := by
  ext i j; simp [entriesMat]

theorem matEntries_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    matEntries (M + N) = matEntries M + matEntries N := by
  funext q; simp [matEntries]

theorem matEntries_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matEntries (c • M) = c • matEntries M := by
  funext q; simp [matEntries]

theorem matEntries_sum {n : ℕ} {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin n) (Fin n) ℝ) :
    matEntries (∑ i ∈ s, M i) = ∑ i ∈ s, matEntries (M i) := by
  funext q; simp [matEntries, Matrix.sum_apply, Finset.sum_apply]

noncomputable def lin2 {n d : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (S : Fin d → Matrix (Fin n) (Fin n) ℝ) :
    (Fin n × Fin n → ℝ) →ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun z := matEntries (Gᵀ * entriesMat z + entriesMat z * G + ∑ j, (S j)ᵀ * entriesMat z * S j)
  map_add' z w := by
    simp only [entriesMat_add, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib,
      ← matEntries_add]
    congr 1; abel
  map_smul' c z := by
    simp only [entriesMat_smul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, ← smul_add,
      matEntries_smul, RingHom.id_apply]

noncomputable def linQ {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n × Fin n → ℝ) →ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun z := matEntries (Sᵀ * entriesMat z + entriesMat z * S)
  map_add' z w := by
    simp only [entriesMat_add, Matrix.mul_add, Matrix.add_mul, ← matEntries_add]
    congr 1; abel
  map_smul' c z := by
    simp only [entriesMat_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
      matEntries_smul, RingHom.id_apply]

theorem entriesMat_basis_le {n : ℕ} (q : Fin n × Fin n) (i j : Fin n) :
    |entriesMat (Pi.single q (1 : ℝ)) i j| ≤ 1 := by
  simp only [entriesMat, Matrix.of_apply, Pi.single_apply]
  split_ifs <;> simp

theorem lin2_entry_le {n d : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {S : Fin d → Matrix (Fin n) (Fin n) ℝ} {α : ℝ} (hG : ∀ i j, |G i j| ≤ α)
    (hS : ∀ l i j, |S l i j| ≤ α) (q q' : Fin n × Fin n) :
    |LinearMap.toMatrix' (lin2 G S) q q'| ≤
      n * (α * 1) + n * (1 * α) + d * (n * ((n * (α * 1)) * α)) := by
  rw [LinearMap.toMatrix'_apply]
  have hE := entriesMat_basis_le (n := n) q'
  set E := entriesMat (Pi.single q' (1 : ℝ))
  show |(Gᵀ * E + E * G + ∑ j, (S j)ᵀ * E * S j) q.1 q.2| ≤ _
  have h1 := mul_entry_le (M := Gᵀ) (fun i j => hG j i) hE q.1 q.2
  have h2 := mul_entry_le hE hG q.1 q.2
  have h3' : ∀ l, |((S l)ᵀ * E * S l) q.1 q.2| ≤ n * ((n * (α * 1)) * α) := fun l =>
    mul_entry_le (mul_entry_le (M := (S l)ᵀ) (fun i j => hS l j i) hE) (hS l) q.1 q.2
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply]
  have h4 : |∑ l, ((S l)ᵀ * E * S l) q.1 q.2| ≤ d * (n * ((n * (α * 1)) * α)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => h3' l).trans (by simp))
  have := abs_add_le ((Gᵀ * E) q.1 q.2 + (E * G) q.1 q.2) (∑ l, ((S l)ᵀ * E * S l) q.1 q.2)
  have := abs_add_le ((Gᵀ * E) q.1 q.2) ((E * G) q.1 q.2)
  linarith

theorem linQ_entry_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {α : ℝ}
    (hS : ∀ i j, |S i j| ≤ α) (q q' : Fin n × Fin n) :
    |LinearMap.toMatrix' (linQ S) q q'| ≤ n * (α * 1) + n * (1 * α) := by
  rw [LinearMap.toMatrix'_apply]
  have hE := entriesMat_basis_le (n := n) q'
  set E := entriesMat (Pi.single q' (1 : ℝ))
  show |(Sᵀ * E + E * S) q.1 q.2| ≤ _
  have h1 := mul_entry_le (M := Sᵀ) (fun i j => hS j i) hE q.1 q.2
  have h2 := mul_entry_le hE hS q.1 q.2
  rw [Matrix.add_apply]
  have := abs_add_le ((Sᵀ * E) q.1 q.2) ((E * S) q.1 q.2)
  linarith

noncomputable def symV {ι : Type*} (τ : ι → ι) (z : ι → ℝ) : ι → ℝ :=
  fun i => (1 / 2 : ℝ) * (z i + z (τ i))

noncomputable def symL {ι : Type*} [Fintype ι] (τ : ι → ι) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := symV τ
      map_add' := fun z w => by funext i; simp only [symV, Pi.add_apply]; ring
      map_smul' := fun c z => by
        funext i; simp only [symV, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

theorem symL_apply {ι : Type*} [Fintype ι] (τ : ι → ι) (z : ι → ℝ) : symL τ z = symV τ z := rfl

theorem symV_norm_le {ι : Type*} [Fintype ι] (τ : ι → ι) (z : ι → ℝ) : ‖symV τ z‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => ?_
  have h1 := abs_le.mp (show |z i| ≤ ‖z‖ by simpa using norm_le_pi_norm z i)
  have h2 := abs_le.mp (show |z (τ i)| ≤ ‖z‖ by simpa using norm_le_pi_norm z (τ i))
  rw [Real.norm_eq_abs, abs_le]
  simp only [symV]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem entriesMat_symV {n : ℕ} (z : Fin n × Fin n → ℝ) :
    entriesMat (symV Prod.swap z) = (1 / 2 : ℝ) • (entriesMat z + (entriesMat z)ᵀ) := by
  ext i j; simp [entriesMat, symV, Matrix.transpose_apply]

theorem symV_matEntries {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    symV Prod.swap (matEntries X) = matEntries ((1 / 2 : ℝ) • (X + Xᵀ)) := by
  funext q; simp [symV, matEntries, Matrix.transpose_apply]

theorem gen_sym {n d : ℕ} (G H M : Matrix (Fin n) (Fin n) ℝ) (S N : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (hH : Hᵀ = H) :
    Gᵀ * ((1 / 2 : ℝ) • (M + Mᵀ)) + ((1 / 2 : ℝ) • (M + Mᵀ)) * G
      + ∑ j, (S j)ᵀ * ((1 / 2 : ℝ) • (M + Mᵀ)) * S j
      + ∑ j, (S j)ᵀ * ((1 / 2 : ℝ) • (N j + (N j)ᵀ))
      + ∑ j, ((1 / 2 : ℝ) • (N j + (N j)ᵀ)) * S j + H =
    (1 / 2 : ℝ) • ((Gᵀ * M + M * G + ∑ j, (S j)ᵀ * M * S j + ∑ j, (S j)ᵀ * N j
      + ∑ j, N j * S j + H) + (Gᵀ * M + M * G + ∑ j, (S j)ᵀ * M * S j + ∑ j, (S j)ᵀ * N j
      + ∑ j, N j * S j + H)ᵀ) := by
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_sum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, Finset.sum_add_distrib, ← Finset.smul_sum, Matrix.mul_assoc, hH]
  module

end AdjMain

section AdjCtl

variable {n k d : ℕ} {cp : ControlProblem n k d}

theorem contGX (h3 : Assumption3 cp) :
    Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) => gX cp q.1 q.2) :=
  continuous_matrix fun i j => (continuous_apply i).comp (h3.gx_cont.clm_apply continuous_const)

theorem contSX (h3 : Assumption3 cp) (l : Fin d) :
    Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) => σX cp l q.1 q.2) :=
  continuous_matrix fun i j =>
    (continuous_apply i).comp ((h3.σx_cont l).clm_apply continuous_const)

theorem contLX (h3 : Assumption3 cp) :
    Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) => lX cp q.1 q.2) :=
  continuous_pi fun i => h3.lx_cont.clm_apply continuous_const

theorem contGrad (h3 : Assumption3 cp) : Continuous (grad cp.h) :=
  continuous_pi fun i => h3.hx_cont.clm_apply continuous_const

theorem contHess (h3 : Assumption3 cp) : Continuous (hess cp.h) :=
  continuous_matrix fun i j => (h3.hxx_cont.clm_apply continuous_const).clm_apply continuous_const

theorem ham_eq_fun (cp : ControlProblem n k d) (v : Fin k → ℝ) (p : Fin n → ℝ)
    (K : Fin d → Fin n → ℝ) :
    (fun x' => ham cp x' v p K) =
      fun x' => (cp.l x' v + dotL p (cp.g x' v)) + ∑ j, dotL (K j) (cp.σ j x' v) := by
  funext x'; simp [ham, dotL_apply]

theorem ham_contDiff (h3 : Assumption3 cp) (v : Fin k → ℝ) (p : Fin n → ℝ)
    (K : Fin d → Fin n → ℝ) : ContDiff ℝ 2 (fun x' => ham cp x' v p K) := by
  rw [ham_eq_fun]
  exact ((h3.l_c2 v).add ((dotL p).contDiff.comp (h3.g_c2 v))).add
    (ContDiff.sum fun j _ => (dotL (K j)).contDiff.comp (h3.σ_c2 j v))

theorem d2_ham (h3 : Assumption3 cp) (x : Fin n → ℝ) (v : Fin k → ℝ) (p : Fin n → ℝ)
    (K : Fin d → Fin n → ℝ) (a b : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ (fun x' => ham cp x' v p K)) x a b =
      fderiv ℝ (fderiv ℝ (fun x' => cp.l x' v)) x a b
      + p ⬝ᵥ fderiv ℝ (fderiv ℝ (fun x' => cp.g x' v)) x a b
      + ∑ j, K j ⬝ᵥ fderiv ℝ (fderiv ℝ (fun x' => cp.σ j x' v)) x a b := by
  have hl := h3.l_c2 v
  have hg : ContDiff ℝ 2 (fun x' => dotL p (cp.g x' v)) := (dotL p).contDiff.comp (h3.g_c2 v)
  have hs : ∀ j, ContDiff ℝ 2 (fun x' => dotL (K j) (cp.σ j x' v)) := fun j =>
    (dotL (K j)).contDiff.comp (h3.σ_c2 j v)
  rw [ham_eq_fun, d2_add (hl.add hg) (ContDiff.sum fun j _ => hs j), d2_add hl hg,
    d2_sum _ hs]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply]
  rw [d2_clm (h3.g_c2 v), dotL_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [d2_clm (h3.σ_c2 j v), dotL_apply]

theorem hamXX_entry (h3 : Assumption3 cp) (x : Fin n → ℝ) (v : Fin k → ℝ) (p : Fin n → ℝ)
    (K : Fin d → Fin n → ℝ) (a b : Fin n) :
    hamXX cp x v p K a b =
      fderiv ℝ (fderiv ℝ (fun x' => cp.l x' v)) x (Pi.single a 1) (Pi.single b 1)
      + p ⬝ᵥ fderiv ℝ (fderiv ℝ (fun x' => cp.g x' v)) x (Pi.single a 1) (Pi.single b 1)
      + ∑ j, K j ⬝ᵥ fderiv ℝ (fderiv ℝ (fun x' => cp.σ j x' v)) x (Pi.single a 1)
          (Pi.single b 1) := by
  rw [← d2_ham h3]
  rfl

theorem cont_dot {X : Type*} [TopologicalSpace X] {f g : X → Fin n → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => f x ⬝ᵥ g x := by
  simp only [dotProduct]
  fun_prop

theorem contHamXX (h3 : Assumption3 cp) :
    Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) × (Fin d → Fin n → ℝ) =>
      hamXX cp q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  refine continuous_matrix fun a b => ?_
  simp only [hamXX_entry h3]
  have hxv : Continuous (fun q : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) × (Fin d → Fin n → ℝ) =>
      (q.1, q.2.1)) := continuous_fst.prodMk continuous_snd.fst
  have hl : Continuous (fun r : (Fin n → ℝ) × (Fin k → ℝ) =>
      fderiv ℝ (fderiv ℝ (fun x => cp.l x r.2)) r.1 (Pi.single a 1) (Pi.single b 1)) :=
    (h3.lxx_cont.clm_apply continuous_const).clm_apply continuous_const
  have hg : Continuous (fun r : (Fin n → ℝ) × (Fin k → ℝ) =>
      fderiv ℝ (fderiv ℝ (fun x => cp.g x r.2)) r.1 (Pi.single a 1) (Pi.single b 1)) :=
    (h3.gxx_cont.clm_apply continuous_const).clm_apply continuous_const
  have hs : ∀ j, Continuous (fun r : (Fin n → ℝ) × (Fin k → ℝ) =>
      fderiv ℝ (fderiv ℝ (fun x => cp.σ j x r.2)) r.1 (Pi.single a 1) (Pi.single b 1)) :=
    fun j => ((h3.σxx_cont j).clm_apply continuous_const).clm_apply continuous_const
  refine ((hl.comp hxv).add (cont_dot continuous_snd.snd.fst (hg.comp hxv))).add ?_
  exact continuous_finset_sum _ fun j _ =>
    cont_dot ((continuous_apply j).comp continuous_snd.snd.snd) ((hs j).comp hxv)

theorem hess_symm (h3 : Assumption3 cp) (x : Fin n → ℝ) (a b : Fin n) :
    hess cp.h x a b = hess cp.h x b a := by
  simp only [hess, Matrix.of_apply]
  exact (h3.h_c2.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem hamXX_symm (h3 : Assumption3 cp) (x : Fin n → ℝ) (v : Fin k → ℝ) (p : Fin n → ℝ)
    (K : Fin d → Fin n → ℝ) : (hamXX cp x v p K)ᵀ = hamXX cp x v p K := by
  ext a b
  simp only [Matrix.transpose_apply, hamXX, hess, Matrix.of_apply]
  exact ((ham_contDiff h3 v p K).contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem hamXX_le (h3 : Assumption3 cp) {C : ℝ}
    (hC : ∀ (x : Fin n → ℝ) (v : Fin k → ℝ),
      ‖fderiv ℝ (fderiv ℝ (fun x => cp.g x v)) x‖ ≤ C ∧
      (∀ j, ‖fderiv ℝ (fderiv ℝ (fun x => cp.σ j x v)) x‖ ≤ C) ∧
      ‖fderiv ℝ (fderiv ℝ (fun x => cp.l x v)) x‖ ≤ C)
    (x : Fin n → ℝ) (v : Fin k → ℝ) (p : Fin n → ℝ) (K : Fin d → Fin n → ℝ) (a b : Fin n) :
    |hamXX cp x v p K a b| ≤ |C| * (1 + n * ‖p‖ + n * ∑ j, ‖K j‖) := by
  obtain ⟨hg, hs, hl⟩ := hC x v
  rw [hamXX_entry h3]
  set A := fderiv ℝ (fderiv ℝ (fun x' => cp.l x' v)) x (Pi.single a 1) (Pi.single b 1)
  set Bv := fderiv ℝ (fderiv ℝ (fun x' => cp.g x' v)) x (Pi.single a 1) (Pi.single b 1)
  set Sv := fun j => fderiv ℝ (fderiv ℝ (fun x' => cp.σ j x' v)) x (Pi.single a 1) (Pi.single b 1)
  have hA : |A| ≤ |C| := by
    rw [← Real.norm_eq_abs]; exact (clm2_le _ a b).trans (hl.trans (le_abs_self C))
  have hBv : ‖Bv‖ ≤ |C| := (clm2_le _ a b).trans (hg.trans (le_abs_self C))
  have hSv : ∀ j, ‖Sv j‖ ≤ |C| := fun j => (clm2_le _ a b).trans ((hs j).trans (le_abs_self C))
  have hB : |p ⬝ᵥ Bv| ≤ n * (‖p‖ * |C|) :=
    (abs_dot_le _ _).trans (by gcongr)
  have hS : |∑ j, K j ⬝ᵥ Sv j| ≤ ∑ j, n * (‖K j‖ * |C|) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => (abs_dot_le _ _).trans (by gcongr; exact hSv j))
  have e : ∑ j, (n : ℝ) * (‖K j‖ * |C|) = (n * |C|) * ∑ j, ‖K j‖ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have := abs_add_le (A + p ⬝ᵥ Bv) (∑ j, K j ⬝ᵥ Sv j)
  have := abs_add_le A (p ⬝ᵥ Bv)
  calc _ ≤ |A| + |p ⬝ᵥ Bv| + |∑ j, K j ⬝ᵥ Sv j| := by linarith
    _ ≤ |C| + n * (‖p‖ * |C|) + (n * |C|) * ∑ j, ‖K j‖ := by linarith
    _ = |C| * (1 + n * ‖p‖ + n * ∑ j, ‖K j‖) := by ring

theorem lin2_entry_cont (h3 : Assumption3 cp) (q q' : Fin n × Fin n) :
    Continuous (fun r : (Fin n → ℝ) × (Fin k → ℝ) =>
      LinearMap.toMatrix' (lin2 (gX cp r.1 r.2) (fun j => σX cp j r.1 r.2)) q q') := by
  simp only [LinearMap.toMatrix'_apply]
  have hG := contGX h3
  have hS := fun j => contSX h3 j
  set E := entriesMat (Pi.single q' (1 : ℝ))
  show Continuous (fun r : (Fin n → ℝ) × (Fin k → ℝ) => ((gX cp r.1 r.2)ᵀ * E + E * gX cp r.1 r.2
    + ∑ j, (σX cp j r.1 r.2)ᵀ * E * σX cp j r.1 r.2) q.1 q.2)
  fun_prop

theorem linQ_entry_cont (h3 : Assumption3 cp) (l : Fin d) (q q' : Fin n × Fin n) :
    Continuous (fun r : (Fin n → ℝ) × (Fin k → ℝ) =>
      LinearMap.toMatrix' (linQ (σX cp l r.1 r.2)) q q') := by
  simp only [LinearMap.toMatrix'_apply]
  have hS := contSX h3 l
  set E := entriesMat (Pi.single q' (1 : ℝ))
  show Continuous (fun r : (Fin n → ℝ) × (Fin k → ℝ) => ((σX cp l r.1 r.2)ᵀ * E
    + E * σX cp l r.1 r.2) q.1 q.2)
  fun_prop

end AdjCtl

section AdjBSDE

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ}

private theorem adj_itoAdd (hB : IsStdBrownian P B) {T : ℝ≥0} {j : Fin d}
    {H H' J J' : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H J)
    (hJ' : IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) H' J') :
    IsItoIntegral (brownianFiltration hB) P T (fun s ω => B s ω j) (fun s ω => H s ω + H' s ω)
      (fun t ω => J t ω + J' t ω) := ito_add_B hB hJ hJ'

theorem bsde_sym (hB : IsStdBrownian P B) {T : ℝ≥0} {ι : Type*} [Fintype ι] (τ : ι → ι)
    {ξ : Ω → ι → ℝ} {F : ℝ≥0 → Ω → (ι → ℝ) → (Fin d → ι → ℝ) → (ι → ℝ)}
    {p : ℝ≥0 → Ω → ι → ℝ} {K : Fin d → ℝ≥0 → Ω → ι → ℝ}
    (h : SolvesBSDE (brownianFiltration hB) P T B ξ F p K) (hξ : ∀ ω i, ξ ω (τ i) = ξ ω i)
    (hF : ∀ s ω p' K', F s ω (symV τ p') (fun j => symV τ (K' j)) = symV τ (F s ω p' K')) :
    SolvesBSDE (brownianFiltration hB) P T B ξ F (fun s ω => symV τ (p s ω))
      (fun j s ω => symV τ (K j s ω)) := by
  obtain ⟨hp, hK, J, hJ, hEq⟩ := h
  have hcont : Continuous (symV τ) := (symL τ).continuous
  refine ⟨L2F_mono (prog_comp hp.1 hcont) hp (fun s ω => symV_norm_le τ _),
    fun j => L2F_mono (prog_comp (hK j).1 hcont) (hK j) (fun s ω => symV_norm_le τ _),
    fun i j t ω => (1 / 2 : ℝ) * (J i j t ω + J (τ i) j t ω), fun i j => ?_, fun t ht => ?_⟩
  · exact ito_smul (adj_itoAdd hB (hJ i j) (hJ (τ i) j)) (1 / 2)
  · filter_upwards [hEq t ht] with ω hω
    obtain ⟨hint, hid⟩ := hω
    have hF' : (fun s : ℝ => F s.toNNReal ω (symV τ (p s.toNNReal ω))
        (fun j => symV τ (K j s.toNNReal ω))) =
        fun s => symL τ (F s.toNNReal ω (p s.toNNReal ω) (fun j => K j s.toNNReal ω)) := by
      funext s; rw [hF]; rfl
    refine ⟨?_, fun i => ?_⟩
    · rw [hF']; exact (symL τ).integrable_comp hint
    · rw [hF', (symL τ).integral_comp_comm hint, symL_apply]
      simp only [symV]
      rw [hid i, hid (τ i), hξ]
      have e : ∑ j, ((1 / 2 : ℝ) * (J i j T ω + J (τ i) j T ω)
          - (1 / 2 : ℝ) * (J i j t ω + J (τ i) j t ω)) =
          (1 / 2 : ℝ) * (∑ j, (J i j T ω - J i j t ω) + ∑ j, (J (τ i) j T ω - J (τ i) j t ω)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]; ring

end AdjBSDE

end Adj

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : ControlProblem n k d}
  {y : ℝ≥0 → Ω → Fin n → ℝ} {u : ℝ≥0 → Ω → Fin k → ℝ}
  {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ}

open Adj in
theorem first_adjoint_exists (hB : IsStdBrownian P B) (h3 : Assumption3 cp)
    (hu : IsAdmissible cp (brownianFiltration hB) P u)
    (hy : SolvesState cp (brownianFiltration hB) P B u y) :
    ∃ p K, SolvesFirstAdjoint cp (brownianFiltration hB) P B y u p K := by
  obtain ⟨C, hC⟩ := h3.bounds
  have hyL : L2F (brownianFiltration hB) P cp.T y := L2F_of_momBdd hy.1 hy.2.1
  have huL : L2F (brownianFiltration hB) P cp.T u := L2F_of_momBdd hu.1 (hu.2.2 2 (by norm_num))
  have hyu := prog_pair hy.1 hu.1
  have hyTm : StronglyMeasurable[brownianFiltration hB cp.T] (y cp.T) := hy.1.stronglyAdapted cp.T
  have hyT : MemLp (y cp.T) 2 P := by
    refine ⟨(hyTm.mono ((brownianFiltration hB).le cp.T)).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    have : ∫⁻ ω, ‖y cp.T ω‖ₑ ^ (2 : ℕ) ∂P < ⊤ :=
      lt_of_le_of_lt (le_iSup₂ (f := fun t (_ : t ≤ cp.T) => ∫⁻ ω, ‖y t ω‖ₑ ^ (2 : ℕ) ∂P)
        cp.T le_rfl) hy.2.1
    simpa [ENNReal.rpow_two] using this
  have hξm : ∀ i, StronglyMeasurable[brownianFiltration hB cp.T]
      (fun ω => grad cp.h (y cp.T ω) i) := fun i =>
    ((continuous_apply i).comp (contGrad h3)).comp_stronglyMeasurable hyTm
  have hξ : ∀ i, MemLp (fun ω => grad cp.h (y cp.T ω) i) 2 P := by
    intro i
    refine MemLp.of_le (((memLp_const (1 : ℝ)).add hyT.norm).const_mul |C|)
      (((hξm i).mono ((brownianFiltration hB).le cp.T)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    have h1 := clm1_entry_le (fderiv ℝ cp.h (y cp.T ω)) i
    have h2 := (hC (y cp.T ω) 0).2.2.2.2.2.2.2.2.2
    simp only [norm_zero, add_zero] at h2
    have h3' : C * (1 + ‖y cp.T ω‖) ≤ |C| * (1 + ‖y cp.T ω‖) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h4 : |C| * (1 + ‖y cp.T ω‖) ≤ ‖|C| * ((1 : ℝ) + ‖y cp.T ω‖)‖ := Real.le_norm_self _
    show ‖fderiv ℝ cp.h (y cp.T ω) (Pi.single i 1)‖ ≤ _
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    linarith
  have hA : ∀ i i', IsStronglyProgressive (brownianFiltration hB)
      (fun s ω => (gX cp (y s ω) (u s ω))ᵀ i i') := fun i i' =>
    prog_comp (F := fun q : (Fin n → ℝ) × (Fin k → ℝ) => (gX cp q.1 q.2)ᵀ i i') hyu
      ((continuous_apply i').comp ((continuous_apply i).comp (contGX h3).matrix_transpose))
  have hCm : ∀ j i i', IsStronglyProgressive (brownianFiltration hB)
      (fun s ω => (σX cp j (y s ω) (u s ω))ᵀ i i') := fun j i i' =>
    prog_comp (F := fun q : (Fin n → ℝ) × (Fin k → ℝ) => (σX cp j q.1 q.2)ᵀ i i') hyu
      ((continuous_apply i').comp ((continuous_apply i).comp (contSX h3 j).matrix_transpose))
  have hAb : ∀ s ω i i', |(gX cp (y s ω) (u s ω))ᵀ i i'| ≤ |C| := fun s ω i i' =>
    (clm_entry_le (fderiv ℝ (fun x' => cp.g x' (u s ω)) (y s ω)) i' i).trans
      ((hC _ _).1.trans (le_abs_self C))
  have hCb : ∀ j s ω i i', |(σX cp j (y s ω) (u s ω))ᵀ i i'| ≤ |C| := fun j s ω i i' =>
    (clm_entry_le (fderiv ℝ (fun x' => cp.σ j x' (u s ω)) (y s ω)) i' i).trans
      (((hC _ _).2.2.1 j).trans (le_abs_self C))
  have hW : L2F (brownianFiltration hB) P cp.T
      (fun s ω => |C| • ((1 : ℝ) + ‖y s ω‖ + ‖u s ω‖)) :=
    L2F_smul (L2F_add (L2F_add (L2F_const 1) (L2F_norm hyL)) (L2F_norm huL)) |C|
  have hf : L2F (brownianFiltration hB) P cp.T (fun s ω => lX cp (y s ω) (u s ω)) := by
    refine L2F_mono (prog_comp (F := fun q : (Fin n → ℝ) × (Fin k → ℝ) => lX cp q.1 q.2) hyu
      (contLX h3)) hW (fun s ω => ?_)
    have h2 := (hC (y s ω) (u s ω)).2.2.2.2.2.2.2.2.1
    have hl : ‖lX cp (y s ω) (u s ω)‖ ≤ ‖fderiv ℝ (fun x' => cp.l x' (u s ω)) (y s ω)‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
        rw [Real.norm_eq_abs]; exact clm1_entry_le _ i
    have h3' : C * (1 + ‖y s ω‖ + ‖u s ω‖) ≤ |C| * (1 + ‖y s ω‖ + ‖u s ω‖) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h4 : |C| * (1 + ‖y s ω‖ + ‖u s ω‖) ≤ ‖|C| • ((1 : ℝ) + ‖y s ω‖ + ‖u s ω‖)‖ :=
      Real.le_norm_self _
    linarith
  obtain ⟨p, K, h⟩ := linear_bsde_exists (T := cp.T) hB (fun ω => grad cp.h (y cp.T ω)) hξm hξ
    (fun s ω => (gX cp (y s ω) (u s ω))ᵀ) (fun j s ω => (σX cp j (y s ω) (u s ω))ᵀ) |C|
    hA hCm hAb hCb (fun s ω => lX cp (y s ω) (u s ω)) hf
  exact ⟨p, K, h⟩

open Adj in
theorem second_adjoint_exists (hB : IsStdBrownian P B) (h3 : Assumption3 cp)
    (hu : IsAdmissible cp (brownianFiltration hB) P u)
    (hy : SolvesState cp (brownianFiltration hB) P B u y)
    {p : ℝ≥0 → Ω → Fin n → ℝ} {K : Fin d → ℝ≥0 → Ω → Fin n → ℝ}
    (h1 : SolvesFirstAdjoint cp (brownianFiltration hB) P B y u p K) :
    ∃ (Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ) (Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ),
      (∀ t ≤ cp.T, ∀ ω, (Pm t ω).IsSymm) ∧ (∀ j, ∀ t ≤ cp.T, ∀ ω, (Q j t ω).IsSymm) ∧
      SolvesSecondAdjoint cp (brownianFiltration hB) P B y u p K Pm Q := by
  obtain ⟨C, hC⟩ := h3.bounds
  have hyu := prog_pair hy.1 hu.1
  have hyTm : StronglyMeasurable[brownianFiltration hB cp.T] (y cp.T) := hy.1.stronglyAdapted cp.T
  have hpL : L2F (brownianFiltration hB) P cp.T p := h1.1
  have hKL : ∀ j, L2F (brownianFiltration hB) P cp.T (K j) := h1.2.1
  have hKv : IsStronglyProgressive (brownianFiltration hB) (fun s ω => fun j => K j s ω) :=
    fun i => (@measurable_pi_lambda _ _ _ (Subtype.instMeasurableSpace.prod
      (brownianFiltration hB i)) _ _ fun j => ((hKL j).1 i).measurable).stronglyMeasurable
  have hq := prog_pair hy.1 (prog_pair hu.1 (prog_pair hpL.1 hKv))

  have hGb : ∀ x v (i j : Fin n), |gX cp x v i j| ≤ |C| := fun x v i j =>
    (clm_entry_le (fderiv ℝ (fun x' => cp.g x' v) x) i j).trans ((hC _ _).1.trans (le_abs_self C))
  have hSb : ∀ l x v (i j : Fin n), |σX cp l x v i j| ≤ |C| := fun l x v i j =>
    (clm_entry_le (fderiv ℝ (fun x' => cp.σ l x' v) x) i j).trans
      (((hC _ _).2.2.1 l).trans (le_abs_self C))
  set L : ℝ := n * (|C| * 1) + n * (1 * |C|) + d * (n * ((n * (|C| * 1)) * |C|)) with hLdef
  set A : ℝ≥0 → Ω → Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := fun s ω =>
    LinearMap.toMatrix' (lin2 (gX cp (y s ω) (u s ω)) (fun j => σX cp j (y s ω) (u s ω)))
  set Cm : Fin d → ℝ≥0 → Ω → Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := fun l s ω =>
    LinearMap.toMatrix' (linQ (σX cp l (y s ω) (u s ω)))
  have hA : ∀ q q', IsStronglyProgressive (brownianFiltration hB) (fun s ω => A s ω q q') :=
    fun q q' => prog_comp (F := fun r : (Fin n → ℝ) × (Fin k → ℝ) =>
      LinearMap.toMatrix' (lin2 (gX cp r.1 r.2) (fun j => σX cp j r.1 r.2)) q q') hyu
      (lin2_entry_cont h3 q q')
  have hCm : ∀ l q q', IsStronglyProgressive (brownianFiltration hB) (fun s ω => Cm l s ω q q') :=
    fun l q q' => prog_comp (F := fun r : (Fin n → ℝ) × (Fin k → ℝ) =>
      LinearMap.toMatrix' (linQ (σX cp l r.1 r.2)) q q') hyu (linQ_entry_cont h3 l q q')
  have hAb : ∀ s ω q q', |A s ω q q'| ≤ L := fun s ω q q' =>
    lin2_entry_le (hGb _ _) (fun l => hSb l _ _) q q'
  have hCb : ∀ l s ω q q', |Cm l s ω q q'| ≤ L := fun l s ω q q' =>
    (linQ_entry_le (hSb l _ _) q q').trans (le_add_of_nonneg_right (by positivity))

  have hξm : ∀ q : Fin n × Fin n, StronglyMeasurable[brownianFiltration hB cp.T]
      (fun ω => matEntries (hess cp.h (y cp.T ω)) q) := fun q =>
    ((continuous_apply q.2).comp ((continuous_apply q.1).comp (contHess h3))).comp_stronglyMeasurable
      hyTm
  have hξ : ∀ q : Fin n × Fin n, MemLp (fun ω => matEntries (hess cp.h (y cp.T ω)) q) 2 P :=
    fun q => MemLp.of_bound ((hξm q).mono ((brownianFiltration hB).le cp.T)).aestronglyMeasurable
      |C| (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact (clm2_le _ q.1 q.2).trans (((hC (y cp.T ω) 0).2.2.2.2.2.1).trans (le_abs_self C)))

  have hHb : ∀ s ω, ‖matEntries (hamXX cp (y s ω) (u s ω) (p s ω) (fun j => K j s ω))‖ ≤
      ‖|C| • ((1 : ℝ) + (n : ℝ) • ‖p s ω‖ + (n : ℝ) • ∑ j, ‖K j s ω‖)‖ := fun s ω => by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun q => ?_
    rw [Real.norm_eq_abs]
    refine (hamXX_le h3 (fun x v => ⟨(hC x v).2.1, (hC x v).2.2.2.1, (hC x v).2.2.2.2.1⟩)
      _ _ _ _ q.1 q.2).trans ?_
    simp only [smul_eq_mul]
    exact Real.le_norm_self _
  have hf : L2F (brownianFiltration hB) P cp.T
      (fun s ω => matEntries (hamXX cp (y s ω) (u s ω) (p s ω) (fun j => K j s ω))) :=
    L2F_mono (prog_comp (F := fun r : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) ×
        (Fin d → Fin n → ℝ) => matEntries (hamXX cp r.1 r.2.1 r.2.2.1 r.2.2.2)) hq
        (continuous_pi fun q => (continuous_apply q.2).comp
          ((continuous_apply q.1).comp (contHamXX h3))))
      (L2F_smul (L2F_add (L2F_add (L2F_const 1) (L2F_smul (L2F_norm hpL) n))
        (L2F_smul (L2F_finsum Finset.univ fun j => L2F_norm (hKL j)) n)) |C|) hHb
  obtain ⟨P0, Q0, h0⟩ := linear_bsde_exists (T := cp.T) hB
    (fun ω => matEntries (hess cp.h (y cp.T ω))) hξm hξ A Cm L hA hCm hAb hCb _ hf
  have hgen : (fun s ω (p' : Fin n × Fin n → ℝ) (K' : Fin d → Fin n × Fin n → ℝ) =>
      A s ω *ᵥ p' + ∑ j, Cm j s ω *ᵥ K' j
        + matEntries (hamXX cp (y s ω) (u s ω) (p s ω) (fun j => K j s ω))) =
      (fun s ω P' Q' => matEntries
      ((gX cp (y s ω) (u s ω))ᵀ * entriesMat P' + entriesMat P' * gX cp (y s ω) (u s ω)
        + ∑ j, (σX cp j (y s ω) (u s ω))ᵀ * entriesMat P' * σX cp j (y s ω) (u s ω)
        + ∑ j, (σX cp j (y s ω) (u s ω))ᵀ * entriesMat (Q' j)
        + ∑ j, entriesMat (Q' j) * σX cp j (y s ω) (u s ω)
        + hamXX cp (y s ω) (u s ω) (p s ω) (fun j => K j s ω))) := by
    funext s ω p' K'
    simp only [A, Cm, LinearMap.toMatrix'_mulVec, lin2, linQ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← matEntries_sum, ← matEntries_add, ← matEntries_add]
    congr 1
    simp only [Finset.sum_add_distrib]
    abel
  rw [hgen] at h0
  have hS := bsde_sym hB Prod.swap h0 (fun ω q => hess_symm h3 _ q.2 q.1) (fun s ω p' K' => by
    simp only [entriesMat_symV, symV_matEntries]
    congr 1
    exact gen_sym _ _ _ _ (fun j => entriesMat (K' j)) (hamXX_symm h3 _ _ _ _))
  refine ⟨fun s ω => entriesMat (symV Prod.swap (P0 s ω)),
    fun j s ω => entriesMat (symV Prod.swap (Q0 j s ω)), fun t _ ω => ?_, fun j t _ ω => ?_, hS⟩
  · refine Matrix.IsSymm.ext fun a b => ?_
    simp only [entriesMat, symV, Matrix.of_apply, Prod.swap_prod_mk]
    ring
  · refine Matrix.IsSymm.ext fun a b => ?_
    simp only [entriesMat, symV, Matrix.of_apply, Prod.swap_prod_mk]
    ring

end Peng1990.SMP
end

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : Peng1990.SMP.ControlProblem n k d} {y : ℝ≥0 → Ω → Fin n → ℝ}
  {u : ℝ≥0 → Ω → Fin k → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B) (h3 : Peng1990.SMP.Assumption3 cp)
  (hu : Peng1990.SMP.IsAdmissible cp (Peng1990.SMP.brownianFiltration hB) P u)
  (hy : Peng1990.SMP.SolvesState cp (Peng1990.SMP.brownianFiltration hB) P B u y) {p : ℝ≥0 → Ω → Fin n → ℝ}
  {K : Fin d → ℝ≥0 → Ω → Fin n → ℝ}
  (h1 : Peng1990.SMP.SolvesFirstAdjoint cp (Peng1990.SMP.brownianFiltration hB) P B y u p K) :
    ∃ (Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ) (Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ),
      (∀ t ≤ cp.T, ∀ ω, (Pm t ω).IsSymm) ∧ (∀ j, ∀ t ≤ cp.T, ∀ ω, (Q j t ω).IsSymm) ∧
      SolvesSecondAdjoint cp (brownianFiltration hB) P B y u p K Pm Q := by
  apply Peng1990.SMP.second_adjoint_exists <;> assumption

