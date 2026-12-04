-- Prove2me | solution 1 for GEPPGrowth.Main.covLaw_eq_law_actualCov
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-04T15:20:19.93177+00:00
-- url     : https://prove2.me/submissions/6f23a123-af6b-4926-af98-c6dfec1cb245

import Definitions.hex_33.hex_eb.Def_GEPPGrowth_Main_Process
import Theorems.hex_40.hex_35.Thm_GEPPGrowth_Main_lemma_4_13

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ENNReal

noncomputable section

namespace GEPP414

open GEPPGrowth.Main

instance matBorel (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) ℝ) :=
  inferInstanceAs (BorelSpace (Fin a → Fin b → ℝ))

/-- The standard Gaussian on `Fin d → ℝ`. -/
abbrev gam (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => gaussianReal 0 1)

/-- The `n × n` standard Gaussian matrix law. -/
abbrev gM (n : ℕ) : Measure (Mat n) := GaussianMatrix.gaussianMatrix n n

instance gM_prob (n : ℕ) : IsProbabilityMeasure (gM n) :=
  GaussianMatrix.gaussianMatrix_isProbabilityMeasure n n

/-! ### Measurability of the Gaussian kernel `S ↦ normal S` -/

open scoped Matrix.Norms.L2Operator MatrixOrder in
lemma cont_sqrt (d : ℕ) : ContinuousOn (CFC.sqrt : Mat d → Mat d) {a | 0 ≤ a} :=
  CFC.continuousOn_sqrt

open scoped MatrixOrder in
lemma psd_closed (d : ℕ) : IsClosed {a : Mat d | 0 ≤ a} := by
  have : {a : Mat d | 0 ≤ a} = {a | ∀ i j : Fin d, a j i = a i j} ∩
      ⋂ x : Fin d → ℝ, {a | 0 ≤ x ⬝ᵥ (a *ᵥ x)} := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Matrix.nonneg_iff_posSemidef,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian.ext_iff, star_trivial]
  rw [this]
  refine IsClosed.inter ?_ (isClosed_iInter fun x => isClosed_le continuous_const ?_)
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (by fun_prop) (by fun_prop)
  · simp only [dotProduct, Matrix.mulVec]; fun_prop

open scoped MatrixOrder in
lemma measurable_sqrt (d : ℕ) : Measurable (CFC.sqrt : Mat d → Mat d) := by
  classical
  have : (CFC.sqrt : Mat d → Mat d) =
      Set.piecewise {a : Mat d | 0 ≤ a} CFC.sqrt (fun _ => 0) := by
    funext a
    by_cases ha : 0 ≤ a
    · simp [Set.piecewise, ha]
    · simp only [Set.piecewise, Set.mem_setOf_eq, ha, if_false]
      exact CFC.sqrt_of_not_nonneg ha
  rw [this]
  exact ContinuousOn.measurable_piecewise (cont_sqrt d) continuousOn_const
    (psd_closed d).measurableSet

open scoped MatrixOrder in
lemma normal_eq_map (d : ℕ) (S : Mat d) :
    normal S = (gam d).map (fun y => CFC.sqrt S *ᵥ y) := by
  unfold normal multivariateGaussian
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext y i
  simp

open scoped MatrixOrder in
lemma normal_one (d : ℕ) : normal (1 : Mat d) = gam d := by
  rw [normal_eq_map, CFC.sqrt_one]
  simp [Matrix.one_mulVec, Measure.map_id']

lemma meas_entry {α : Type*} [MeasurableSpace α] {p q : ℕ} {f : α → Matrix (Fin p) (Fin q) ℝ}
    (hf : Measurable f) (a : Fin p) (b : Fin q) : Measurable (fun x => f x a b) :=
  (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hf)

lemma measurable_mulVec (d : ℕ) : Measurable (fun p : Mat d × Vec d => p.1 *ᵥ p.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ =>
    (meas_entry measurable_fst i j).mul ((measurable_pi_apply j).comp measurable_snd)

open scoped MatrixOrder in
lemma measurable_normal (d : ℕ) : Measurable (fun S : Mat d => normal S) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hm : Measurable (fun p : Mat d × Vec d => CFC.sqrt p.1 *ᵥ p.2) :=
    (measurable_mulVec d).comp (((measurable_sqrt d).comp measurable_fst).prodMk measurable_snd)
  have : ∀ S : Mat d, normal S s =
      gam d (Prod.mk S ⁻¹' ((fun p : Mat d × Vec d => CFC.sqrt p.1 *ᵥ p.2) ⁻¹' s)) := by
    intro S
    have hmS : Measurable (fun y : Vec d => CFC.sqrt S *ᵥ y) :=
      (measurable_mulVec d).comp (measurable_const.prodMk measurable_id)
    rw [normal_eq_map, Measure.map_apply hmS hs]
    rfl
  simp_rw [this]
  exact measurable_measure_prodMk_left (hm hs)

lemma measurable_block (m : ℕ) : Measurable (fun S : CovState => block S m) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)

/-- Extension of a vector by zeros. -/
def ext (m : ℕ) (v : Vec m) : ℕ → ℝ := fun i => if h : i < m then v ⟨i, h⟩ else 0

lemma measurable_ext (m : ℕ) : Measurable (ext m) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : i < m
  · simp only [ext, h, dif_pos]; exact measurable_pi_apply _
  · simp only [ext, h, dif_neg, not_false_eq_true]; exact measurable_const

/-! ### Measurability of the covariance update -/

lemma measurable_foldl {α : Type*} [MeasurableSpace α] {k : ℕ}
    (g : α → Fin k → Fin k → Fin k) (hg : ∀ j, Measurable (fun p : α × Fin k => g p.1 p.2 j))
    (l : List (Fin k)) :
    ∀ b : α → Fin k, Measurable b → Measurable (fun a => l.foldl (g a) (b a)) := by
  induction l with
  | nil => intro b hb; simpa using hb
  | cons j l ih => intro b hb; exact ih _ ((hg j).comp (measurable_id.prodMk hb))

lemma measurable_pivot (d : ℕ) : Measurable (fun y : Vec (d+1) => pivot y) := by
  unfold pivot
  refine measurable_foldl _ (fun j => ?_) _ _ measurable_const
  refine measurable_from_prod_countable_left fun b => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  simp only [Set.setOf_or, Set.setOf_and]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).union
    ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter (MeasurableSet.const _))

lemma measurable_compressionAt (d : ℕ) (i : Fin (d+1)) :
    Measurable (fun y : Vec (d+1) => compressionAt y i) := by
  refine measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => ?_
  simp only [compressionAt, eliminationAt, ratiosAt, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.vecMulVec_apply]
  fun_prop

lemma measurable_updateAt (d : ℕ) (i : Fin (d+1)) :
    Measurable (fun p : Mat (d+1) × Vec (d+1) => updateAt p.1 p.2 i) := by
  have hC : Measurable (fun p : Mat (d+1) × Vec (d+1) => compressionAt p.2 i) :=
    (measurable_compressionAt d i).comp measurable_snd
  refine measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => ?_
  simp only [updateAt, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.measurable_sum _ fun e _ => Measurable.mul
    (Finset.measurable_sum _ fun f _ => (meas_entry hC a f).mul (meas_entry measurable_fst f e))
    (meas_entry hC b e)

lemma measurable_update (d : ℕ) :
    Measurable (fun p : Mat (d+1) × Vec (d+1) => updateAt p.1 p.2 (pivot p.2)) := by
  have h : Measurable (fun q : (Mat (d+1) × Vec (d+1)) × Fin (d+1) => updateAt q.1.1 q.1.2 q.2) :=
    measurable_from_prod_countable_left fun i => measurable_updateAt d i
  have h2 : Measurable (fun p : Mat (d+1) × Vec (d+1) => (p, pivot p.2)) :=
    measurable_id.prodMk ((measurable_pivot d).comp measurable_snd)
  have := h.comp h2
  simp only [Function.comp_def] at this
  exact this

lemma measurable_embed (d : ℕ) : Measurable (fun M : Mat d => embed M) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  by_cases hi : i < d
  · by_cases hj : j < d
    · simp only [embed, hi, hj, dif_pos]; exact meas_entry measurable_id _ _
    · simp only [embed, hi, hj, dif_pos, dif_neg, not_false_eq_true]; exact measurable_const
  · simp only [embed, hi, dif_neg, not_false_eq_true]; exact measurable_const

lemma measurable_stateUpdate (m : ℕ) :
    Measurable (fun p : CovState × (ℕ → ℝ) => stateUpdate m p.1 p.2) := by
  cases m with
  | zero => exact measurable_fst
  | succ d =>
    have e : (fun p : CovState × (ℕ → ℝ) => stateUpdate (d+1) p.1 p.2) =
        fun p => embed (updateAt (block p.1 (d+1)) (fun j : Fin (d+1) => p.2 j.val)
          (pivot (fun j : Fin (d+1) => p.2 j.val))) := by
      funext p; simp only [stateUpdate, update]
    rw [e]
    have h1 : Measurable (fun p : CovState × (ℕ → ℝ) =>
        (block p.1 (d+1), (fun j : Fin (d+1) => p.2 j.val))) :=
      ((measurable_block (d+1)).comp measurable_fst).prodMk
        (measurable_pi_lambda _ fun j => (measurable_pi_apply _).comp measurable_snd)
    have := (measurable_embed d).comp ((measurable_update d).comp h1)
    simp only [Function.comp_def] at this
    exact this

lemma covStep_eq (m : ℕ) (S : CovState) :
    covStep m S = (normal (block S m)).map (fun v => stateUpdate m S (ext m v)) := by
  cases m with
  | zero => simp [covStep, stateUpdate, Measure.map_const]
  | succ d =>
    simp only [covStep, stateUpdate]
    congr 2
    funext v
    congr 2
    funext j
    simp [ext, j.isLt]

/-! ### Generic measure-theory helpers -/

lemma bind_apply_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (κ : α → Measure β) {s : Set β} (hs : MeasurableSet s) :
    μ.bind κ s ≤ ∫⁻ a, κ a s ∂μ := by
  by_cases h : AEMeasurable κ μ
  · rw [Measure.bind_apply hs h]
  · simp [Measure.bind, Measure.map_of_not_aemeasurable h]

/-- A set whose outer measure and that of its complement add up to the total mass is
null-measurable (Carathéodory). -/
lemma nullMeasurableSet_of_add {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (S : Set α) (h : μ S + μ Sᶜ ≤ μ Set.univ) : NullMeasurableSet S μ := by
  set T := toMeasurable μ S
  have hST : S ⊆ T := subset_toMeasurable μ S
  have hT : MeasurableSet T := measurableSet_toMeasurable μ S
  have hμT : μ T = μ S := measure_toMeasurable S
  have h1 : μ (Sᶜ ∩ T) + μ (Sᶜ \ T) = μ Sᶜ := measure_inter_add_diff _ hT
  have h2 : Sᶜ \ T = Tᶜ := by
    ext x
    simp only [Set.mem_diff, Set.mem_compl_iff, and_iff_right_iff_imp]
    exact fun hx hS => hx (hST hS)
  have h3 : μ Tᶜ = μ Set.univ - μ T := measure_compl hT (measure_ne_top _ _)
  have h4 : μ Sᶜ ≤ μ Tᶜ := by
    rw [h3, hμT]
    exact ENNReal.le_sub_of_add_le_left (measure_ne_top _ _) h
  have h5 : μ (Sᶜ ∩ T) = 0 := by
    rw [h2] at h1
    have : μ (Sᶜ ∩ T) + μ Tᶜ ≤ 0 + μ Tᶜ := by rw [zero_add, h1]; exact h4
    exact le_antisymm (ENNReal.le_of_add_le_add_right (measure_ne_top _ _) this) bot_le
  refine hT.nullMeasurableSet.congr ?_
  refine (ae_eq_set.2 ⟨?_, ?_⟩)
  · rw [Set.diff_eq, Set.inter_comm]; exact h5
  · rw [Set.diff_eq_empty.2 hST]; exact measure_empty

/-! ### One step of the coupling -/

/-- If, conditionally on `F A`, the residual column `actualColumn A t` has the Gaussian law with
covariance `block (c (F A)) (n-t)`, then the covariance process at time `t+1` is dominated by the
law of `actualCov A (t+1)`, given the same at time `t`. -/
lemma step (n t : ℕ) {X : Type*} [MeasurableSpace X] (F : Mat n → X) (hF : Measurable F)
    (c : X → CovState) (hc : Measurable c) (hcF : ∀ A, c (F A) = actualCov A t)
    (hjoint : ∀ H B, MeasurableSet H → MeasurableSet B →
      gM n {A | F A ∈ H ∧ actualColumn A t ∈ B} =
        ∫⁻ A in {A | F A ∈ H}, normal (block (c (F A)) (n-t)) (ext (n-t) ⁻¹' B) ∂(gM n))
    (IH : ∀ E, MeasurableSet E → covLaw n t E ≤ gM n {A | actualCov A t ∈ E}) :
    ∀ E, MeasurableSet E → covLaw n (t+1) E ≤ gM n {A | actualCov A (t+1) ∈ E} := by
  intro E hE
  set m := n - t with hm
  have hκm : Measurable (fun x : X => (normal (block (c x) m)).map (ext m)) :=
    (Measure.measurable_map _ (measurable_ext m)).comp
      ((measurable_normal m).comp ((measurable_block m).comp hc))
  let κ : Kernel X (ℕ → ℝ) := ⟨fun x => (normal (block (c x) m)).map (ext m), hκm⟩
  have hκ : ∀ x B, MeasurableSet B → κ x B = normal (block (c x) m) (ext m ⁻¹' B) :=
    fun x B hB => Measure.map_apply (measurable_ext m) hB
  haveI : IsMarkovKernel κ :=
    ⟨fun x => Measure.isProbabilityMeasure_map (measurable_ext m).aemeasurable⟩
  set Y : Mat n → ℕ → ℝ := fun A => actualColumn A t
  -- the residual column is a.e.-measurable
  have hY : AEMeasurable Y (gM n) := by
    refine NullMeasurable.aemeasurable fun B hB => ?_
    refine nullMeasurableSet_of_add _ _ ?_
    have e1 := hjoint Set.univ B MeasurableSet.univ hB
    have e2 := hjoint Set.univ Bᶜ MeasurableSet.univ hB.compl
    simp only [Set.mem_univ, true_and, Set.setOf_true, Measure.restrict_univ] at e1 e2
    have hs : (Y ⁻¹' B)ᶜ = {A | actualColumn A t ∈ Bᶜ} := rfl
    have hmB : Measurable (fun A => normal (block (c (F A)) m) (ext m ⁻¹' B)) := by
      have : (fun A => normal (block (c (F A)) m) (ext m ⁻¹' B)) = (fun x => κ x B) ∘ F := by
        funext A; exact (hκ _ _ hB).symm
      rw [this]; exact (Kernel.measurable_coe κ hB).comp hF
    rw [hs, show Y ⁻¹' B = {A | actualColumn A t ∈ B} from rfl, e1, e2,
      ← lintegral_add_left hmB]
    simp only [Set.preimage_compl]
    have : ∀ A : Mat n, normal (block (c (F A)) m) (ext m ⁻¹' B) +
        normal (block (c (F A)) m) (ext m ⁻¹' B)ᶜ = 1 := by
      intro A
      rw [measure_add_measure_compl ((measurable_ext m) hB), measure_univ]
    simp_rw [this]
    simp
  have hFY : AEMeasurable (fun A => (F A, Y A)) (gM n) := hF.aemeasurable.prodMk hY
  -- the joint law of `(F A, Y A)`
  have hjl : (gM n).map (fun A => (F A, Y A)) = ((gM n).map F) ⊗ₘ κ := by
    haveI : IsProbabilityMeasure ((gM n).map (fun A => (F A, Y A))) :=
      Measure.isProbabilityMeasure_map hFY
    haveI : IsProbabilityMeasure ((gM n).map F) := Measure.isProbabilityMeasure_map hF.aemeasurable
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨H, hH, B, hB, rfl⟩
      rw [Measure.map_apply_of_aemeasurable hFY (hH.prod hB), Measure.compProd_apply_prod hH (show MeasurableSet B from hB),
        setLIntegral_map hH (Kernel.measurable_coe κ hB) hF]
      have := hjoint H B hH hB
      simp_rw [hκ _ _ hB]
      exact this
    · simp [measure_univ]
  set G : Set (X × (ℕ → ℝ)) := {p | stateUpdate m (c p.1) p.2 ∈ E}
  have hG : MeasurableSet G :=
    (measurable_stateUpdate m).comp ((hc.comp measurable_fst).prodMk measurable_snd) hE
  have key : gM n {A | actualCov A (t+1) ∈ E} =
      ∫⁻ A, covStep m (actualCov A t) E ∂(gM n) := by
    have h1 : {A | actualCov A (t+1) ∈ E} = (fun A => (F A, Y A)) ⁻¹' G := by
      ext A
      simp only [G, Set.mem_setOf_eq, Set.mem_preimage, hcF]
      rfl
    rw [h1, ← Measure.map_apply_of_aemeasurable hFY hG, hjl, Measure.compProd_apply hG,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hG) hF]
    refine lintegral_congr fun A => ?_
    have hmeas : Measurable (fun v => stateUpdate m (actualCov A t) (ext m v)) :=
      (measurable_stateUpdate m).comp (measurable_const.prodMk (measurable_ext m))
    rw [covStep_eq, Measure.map_apply hmeas hE, hκ _ _ (measurable_prodMk_left hG), ← hcF]
    rfl
  have hmeasC : Measurable (fun A : Mat n => actualCov A t) := by
    have : (fun A : Mat n => actualCov A t) = c ∘ F := by funext A; exact (hcF A).symm
    rw [this]; exact hc.comp hF
  have hle : covLaw n t ≤ (gM n).map (fun A => actualCov A t) :=
    Measure.le_iff.2 fun s hs => by rw [Measure.map_apply hmeasC hs]; exact IH s hs
  calc covLaw n (t+1) E = (covLaw n t).bind (covStep m) E := rfl
    _ ≤ ∫⁻ S, covStep m S E ∂(covLaw n t) := bind_apply_le _ _ hE
    _ ≤ ∫⁻ S, covStep m S E ∂((gM n).map (fun A => actualCov A t)) := lintegral_mono' hle le_rfl
    _ ≤ ∫⁻ A, covStep m (actualCov A t) E ∂(gM n) := lintegral_map_le _ _
    _ = _ := key.symm

/-! ### The coupling `covLaw n K ≤ law of actualCov A K` -/

lemma block_embed {d : ℕ} (M : Mat d) : block (embed M) d = M := by
  ext i j; simp [block, embed]

lemma gM_map_col (n : ℕ) (j : Fin n) : (gM n).map (fun A i => A i j) = gam n := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (f := fun (_ : Fin n) (x : Fin n → ℝ) => x j) (fun _ => (measurable_pi_apply j).aemeasurable)
  change (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1).map
    (fun A i => A i j) = gam n
  rw [h]
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) j).map_eq

lemma columnsLaw_map_col {d : ℕ} (S : Mat d) (m : ℕ) (j : Fin m) :
    (columnsLaw S m).map (fun M i => M i j) = normal S := by
  unfold columnsLaw
  have hT : Measurable (fun z : Fin m → Vec d => (fun i j => z j i : Matrix (Fin d) (Fin m) ℝ)) := by
    change Measurable (fun z : Fin m → Vec d => fun i j => z j i)
    fun_prop
  have hC : Measurable (fun M : Matrix (Fin d) (Fin m) ℝ => fun i => M i j) :=
    measurable_pi_lambda _ fun i => meas_entry measurable_id i j
  rw [Measure.map_map hC hT]
  exact (measurePreserving_eval (fun _ : Fin m => normal S) j).map_eq

lemma actualColumn_eq {n : ℕ} (A : Mat n) (K : ℕ) (hK : K < n) :
    actualColumn A K = ext (n-K) (fun i => residual A K i ⟨0, by omega⟩) := by
  funext i
  by_cases hi : i < n - K
  · have hi' : i + K < n := by omega
    simp [actualColumn, ext, GEPPGrowth.Main.residual, hi, hi', hK]
  · have hi' : ¬ i + K < n := by omega
    simp [actualColumn, ext, hi, hi']

lemma coupling (n : ℕ) : ∀ K, K < n → ∀ E, MeasurableSet E →
    covLaw n K E ≤ gM n {A | actualCov A K ∈ E}
  | 0, _ => fun E hE => by
      show Measure.dirac (embed (1 : Mat n)) E ≤ gM n {A | embed (1 : Mat n) ∈ E}
      by_cases h : embed (1 : Mat n) ∈ E
      · simp [h]
      · rw [Measure.dirac_apply' _ hE]; simp [h]
  | K+1, hK => by
      have IH := coupling n K (by omega)
      rcases Nat.eq_zero_or_pos K with rfl | hpos
      · refine step n 0 (X := Unit) (fun _ => ()) measurable_const (fun _ => embed (1 : Mat n))
          measurable_const (fun A => rfl) ?_ IH
        intro H B hH hB
        show gM n {A | () ∈ H ∧ actualColumn A 0 ∈ B} =
          ∫⁻ A in {A : Mat n | () ∈ H}, normal (block (embed (1 : Mat n)) n) (ext n ⁻¹' B) ∂gM n
        by_cases h : () ∈ H
        · have hcol : ∀ A : Mat n, actualColumn A 0 = ext n (fun i => A i ⟨0, by omega⟩) := by
            intro A; rw [actualColumn_eq A 0 (by omega)]; rfl
          simp only [h, true_and, Set.setOf_true, Measure.restrict_univ, lintegral_const,
            measure_univ, mul_one, hcol]
          rw [block_embed, normal_one]
          have hcm : Measurable (fun A : Mat n => fun i => A i ⟨0, by omega⟩) :=
            measurable_pi_lambda _ fun i => meas_entry measurable_id i _
          rw [← gM_map_col n ⟨0, by omega⟩, Measure.map_apply hcm ((measurable_ext n) hB)]
          rfl
        · simp [h]
      · have hK' : K ≤ n := by omega
        have h413 : HasResidualLaw n K hK' := (lemma_4_13 n (K+1) (by omega) (by omega)).1
        obtain ⟨⟨c, hc, hcF⟩, hrl⟩ := h413
        have hF : Measurable (fun A : Mat n => firstColumns hK' A) :=
          measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => meas_entry measurable_id _ _
        refine step n K (firstColumns hK') hF c hc hcF ?_ IH
        intro H B hH hB
        have h0 : 0 < n - K := by omega
        have hcm : Measurable (fun M : Mat (n-K) => ext (n-K) (fun i => M i ⟨0, h0⟩)) :=
          (measurable_ext _).comp (measurable_pi_lambda _ fun i => meas_entry measurable_id i _)
        have : gM n {A | firstColumns hK' A ∈ H ∧
              residual A K ∈ (fun M : Mat (n-K) => ext (n-K) (fun i => M i ⟨0, h0⟩)) ⁻¹' B} =
            ∫⁻ A in {A : Mat n | firstColumns hK' A ∈ H}, columnsLaw (block (actualCov A K) (n-K)) (n-K)
              ((fun M : Mat (n-K) => ext (n-K) (fun i => M i ⟨0, h0⟩)) ⁻¹' B) ∂gM n :=
          hrl H _ hH (hcm hB)
        have hset : {A : Mat n | firstColumns hK' A ∈ H ∧ actualColumn A K ∈ B} =
            {A | firstColumns hK' A ∈ H ∧
              residual A K ∈ (fun M : Mat (n-K) => ext (n-K) (fun i => M i ⟨0, h0⟩)) ⁻¹' B} := by
          ext A; simp only [Set.mem_setOf_eq, Set.mem_preimage, actualColumn_eq A K (by omega)]
        rw [hset]
        refine this.trans (setLIntegral_congr_fun ?_ (fun A _ => ?_))
        · exact hF hH
        · have hcol : Measurable (fun M : Mat (n-K) => fun i => M i ⟨0, h0⟩) :=
            measurable_pi_lambda _ fun i => meas_entry measurable_id i _
          rw [hcF A, ← columnsLaw_map_col _ (n-K) ⟨0, h0⟩, Measure.map_apply hcol ((measurable_ext _) hB)]
          rfl

/-! ### Laws of Gaussian submatrices and their Gram determinants -/


/-! ### From the one-sided coupling to equality of laws -/

lemma measurable_covStep (m : ℕ) : Measurable (covStep m) := by
  have hκm : Measurable (fun S : CovState => normal (block S m)) :=
    (measurable_normal m).comp (measurable_block m)
  let κ : Kernel CovState (Vec m) := ⟨fun S => normal (block S m), hκm⟩
  haveI : IsMarkovKernel κ :=
    ⟨fun S => by change IsProbabilityMeasure (normal (block S m)); infer_instance⟩
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have hf : Measurable (fun p : CovState × Vec m => stateUpdate m p.1 (ext m p.2)) :=
    (measurable_stateUpdate m).comp (measurable_fst.prodMk ((measurable_ext m).comp measurable_snd))
  have hG : MeasurableSet ((fun p : CovState × Vec m => stateUpdate m p.1 (ext m p.2)) ⁻¹' E) :=
    hf hE
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ) hG
  have heq : (fun S : CovState => covStep m S E) = fun S => κ S (Prod.mk S ⁻¹'
      ((fun p : CovState × Vec m => stateUpdate m p.1 (ext m p.2)) ⁻¹' E)) := by
    funext S
    have hm : Measurable (fun v : Vec m => stateUpdate m S (ext m v)) :=
      (measurable_stateUpdate m).comp (measurable_const.prodMk (measurable_ext m))
    rw [covStep_eq, Measure.map_apply hm hE]
    rfl
  rw [heq]; exact h

instance covStep_prob (m : ℕ) (S : CovState) : IsProbabilityMeasure (covStep m S) := by
  rw [covStep_eq]
  exact Measure.isProbabilityMeasure_map
    ((measurable_stateUpdate m).comp (measurable_const.prodMk (measurable_ext m))).aemeasurable

instance covLaw_prob (n : ℕ) : ∀ t, IsProbabilityMeasure (covLaw n t)
  | 0 => by change IsProbabilityMeasure (Measure.dirac _); infer_instance
  | t+1 => by
      haveI := covLaw_prob n t
      refine ⟨?_⟩
      change (covLaw n t).bind (covStep (n-t)) Set.univ = 1
      rw [Measure.bind_apply MeasurableSet.univ (measurable_covStep _).aemeasurable]
      simp

lemma measurable_actualCov (n : ℕ) (t : ℕ) (ht : t < n) :
    Measurable (fun A : Mat n => actualCov A t) := by
  rcases Nat.eq_zero_or_pos t with rfl | hpos
  · exact measurable_const
  · have hK' : t ≤ n := by omega
    obtain ⟨⟨c, hc, hcF⟩, -⟩ : HasResidualLaw n t hK' :=
      (lemma_4_13 n (t+1) (by omega) (by omega)).1
    have hF : Measurable (fun A : Mat n => firstColumns hK' A) :=
      measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => meas_entry measurable_id _ _
    have : (fun A : Mat n => actualCov A t) = c ∘ (fun A => firstColumns hK' A) := by
      funext A; exact (hcF A).symm
    rw [this]; exact hc.comp hF

end GEPP414

open GEPP414 in
theorem solution (n t : ℕ) (ht : t < n) :
    (GaussianMatrix.gaussianMatrix n n).map (fun A => GEPPGrowth.Main.actualCov A t) =
      GEPPGrowth.Main.covLaw n t := by
  have hm := measurable_actualCov n t ht
  haveI : IsProbabilityMeasure ((gM n).map (fun A => GEPPGrowth.Main.actualCov A t)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  have hle : GEPPGrowth.Main.covLaw n t ≤ (gM n).map (fun A => GEPPGrowth.Main.actualCov A t) :=
    Measure.le_iff.2 fun s hs => by
      rw [Measure.map_apply hm hs]; exact coupling n t ht s hs
  exact (Measure.eq_of_le_of_measure_univ_eq hle (by simp)).symm
