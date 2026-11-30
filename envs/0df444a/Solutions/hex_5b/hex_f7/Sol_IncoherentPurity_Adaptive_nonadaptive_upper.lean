-- Prove2me | solution 1 for IncoherentPurity.Adaptive.nonadaptive_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:36:48.822592+00:00
-- url     : https://prove2.me/submissions/edc9238d-b34b-4257-87d5-e88d3621905e

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Theorems.hex_2d.hex_c7.Thm_IncoherentPurity_Adaptive_uniform_variance
import Theorems.hex_f3.hex_26.Thm_IncoherentPurity_Adaptive_haar_averages

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

namespace NonadUpAux

variable {d : ℕ}


def emb {O : Type} (n : ℕ) (y : Fin n → O) : ℕ → (Unit ⊕ O) :=
  fun i => if h : i < n then Sum.inr (y ⟨i, h⟩) else Sum.inl ()

lemma emb_snoc {O : Type} (n : ℕ) (y : Fin n → O) (j : O) :
    emb (n+1) (Fin.snoc y j : Fin (n+1) → O) = fun i => if i = n then Sum.inr j else emb n y i := by
  funext i
  unfold emb
  by_cases hi : i = n
  · subst hi; simp [Fin.snoc]
  · by_cases hlt : i < n
    · have : i < n+1 := by omega
      simp [hi, hlt, this, Fin.snoc]
    · have : ¬ i < n+1 := by omega
      simp [hi, hlt, this]

variable (P : Protocol d)

def updG (n : ℕ) (p : (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome) :
    P.Seed × (ℕ → (Unit ⊕ P.Outcome)) :=
  (p.1.1, fun i => if i = n then Sum.inr p.2 else p.1.2 i)

lemma measurable_updG (n : ℕ) : Measurable (updG P n) := by
  unfold updG
  refine (measurable_fst.comp measurable_fst).prodMk ?_
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases hi : i = n
  · simp only [hi, if_true]; exact measurable_inr.comp measurable_snd
  · simp only [hi, if_false]; exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)

def stepK (n : ℕ) (ρ : State d) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :=
  (P.step n (ρ,h)).map (fun y => (h.1, fun i => if i = n then Sum.inr y else h.2 i))

lemma measurable_stepK (n : ℕ) (ρ : State d) : Measurable (stepK P n ρ) := by
  have := P.step_markov n
  let κ : Kernel (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) P.Outcome :=
    (P.step n).comap (fun h => (ρ,h)) (measurable_const.prodMk measurable_id)
  refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
  have hG := measurable_updG P n
  have : (fun h => stepK P n ρ h s) = fun h => κ h (Prod.mk h ⁻¹' (updG P n ⁻¹' s)) := by
    funext h
    simp only [stepK, κ, Kernel.comap_apply]
    exact Measure.map_apply (hG.comp measurable_prodMk_left) hs
  rw [this]
  exact Kernel.measurable_kernel_prodMk_left (hG hs)

lemma transcriptLaw_succ (ρ : State d) (n : ℕ) :
    transcriptLaw P ρ (n+1) = (transcriptLaw P ρ n).bind (stepK P n ρ) := rfl

/-- Transcript law of a protocol whose step kernels depend only on the seed. -/
theorem lintegral_transcript [Fintype P.Outcome] [MeasurableSingletonClass P.Outcome]
    (ρ : State d) (κ : ℕ → Kernel P.Seed P.Outcome)
    (hκ : ∀ t h, P.step t (ρ, h) = κ t h.1) (n : ℕ)
    (f : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ h, f h ∂(transcriptLaw P ρ n) =
      ∑ y : Fin n → P.Outcome, ∫⁻ r, (∏ i : Fin n, κ (i : ℕ) r {y i}) * f (r, emb n y) ∂P.seedLaw := by
  induction n generalizing f with
  | zero =>
    show ∫⁻ h, f h ∂(P.seedLaw.map (fun r => (r, fun _ => Sum.inl ()))) = _
    have hmeas : Measurable (fun r : P.Seed => (r, fun _ : ℕ => (Sum.inl () : Unit ⊕ P.Outcome))) :=
      measurable_id.prodMk measurable_const
    rw [lintegral_map hf hmeas]
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul]
    rfl
  | succ n ih =>
    have hin : ∀ h, ∫⁻ x, f x ∂(stepK P n ρ h) =
        ∑ j, κ n h.1 {j} * f (updG P n (h, j)) := by
      intro h
      unfold stepK
      have hmeas : Measurable (fun y => (h.1, fun i => if i = n then Sum.inr y else h.2 i)) :=
        (measurable_updG P n).comp measurable_prodMk_left
      rw [hκ, lintegral_map hf hmeas, lintegral_fintype]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mul_comm]; rfl
    rw [transcriptLaw_succ, Measure.lintegral_bind (measurable_stepK P n ρ).aemeasurable
      hf.aemeasurable]
    simp_rw [hin]
    have hm : Measurable (fun h : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) =>
        ∑ j, κ n h.1 {j} * f (updG P n (h, j))) := by
      refine Finset.measurable_sum _ (fun j _ => ?_)
      exact ((Kernel.measurable_coe (κ n) (measurableSet_singleton j)).comp measurable_fst).mul
        (hf.comp ((measurable_updG P n).comp (measurable_id.prodMk measurable_const)))
    rw [ih _ hm]
    rw [← (Fin.snocEquiv (fun _ => P.Outcome)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← lintegral_finsetSum]
    · congr 1
      funext r
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hs : (Fin.snocEquiv (fun _ => P.Outcome)) (j, y) = Fin.snoc y j := rfl
      rw [hs, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, emb_snoc, updG]
      ring
    · intro j _
      refine (Finset.measurable_prod _ (fun i _ => Kernel.measurable_coe _
        (measurableSet_singleton _))).mul (hf.comp (measurable_id.prodMk measurable_const))


/-! ### Basis-measurement facts -/

theorem q_nonneg (ρ : State d) (U : Unitary d) (i : Fin d) :
    0 ≤ basisProb ρ.val U i := by
  have h : (star U.val * ρ.val * U.val).PosSemidef := by
    have := ρ.2.1.conjTranspose_mul_mul_same U.val
    simpa [Matrix.star_eq_conjTranspose] using this
  have := h.diag_nonneg (i := i)
  unfold basisProb
  exact (Complex.nonneg_iff.mp this).1

theorem q_sum (ρ : State d) (U : Unitary d) :
    ∑ i, basisProb ρ.val U i = 1 := by
  unfold basisProb
  have h1 : (star U.val * ρ.val * U.val).trace = 1 := by
    have : U.val * star U.val = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, this, Matrix.one_mul]
    exact ρ.2.2
  have := congrArg Complex.re h1
  simpa [Matrix.trace, Complex.re_sum] using this

theorem basisLaw_singleton (ρ : State d) (U : Unitary d) (i : Fin d) :
    basisLaw ρ.val U {i} = ENNReal.ofReal (basisProb ρ.val U i) := by
  classical
  simp [basisLaw, Finset.sum_apply, Measure.dirac_apply', Set.indicator]

theorem basisLaw_prob (ρ : State d) (U : Unitary d) :
    IsProbabilityMeasure (basisLaw ρ.val U) := by
  constructor
  rw [← Set.iUnion_of_singleton (α := Fin d) , measure_iUnion]
  · simp only [basisLaw_singleton, tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => q_nonneg ρ U i), q_sum]
    simp
  · intro i j hij; simpa using hij
  · intro i; exact MeasurableSet.singleton i

theorem fixed_prob {s : ℕ} (ρ : State d) (U : Unitary d) :
    IsProbabilityMeasure (fixedLaw ρ.val U s) := by
  have := basisLaw_prob ρ U
  unfold fixedLaw; infer_instance

theorem w_meas {s : ℕ} (ρ : Op d) (a : Fin s → Fin d) :
    Measurable (fun U : Unitary d => ∏ t, basisProb ρ U (a t)) := by
  have : Continuous (fun U : Unitary d => ∏ t, basisProb ρ U (a t)) := by
    unfold basisProb; fun_prop
  exact this.measurable

theorem fixed_singleton {s : ℕ} (ρ : State d) (U : Unitary d) (a : Fin s → Fin d) :
    fixedLaw ρ.val U s {a} = ENNReal.ofReal (∏ t, basisProb ρ.val U (a t)) := by
  have := basisLaw_prob ρ U
  rw [fixedLaw, ← Set.univ_pi_singleton, Measure.pi_pi,
    ENNReal.ofReal_prod_of_nonneg (fun t _ => q_nonneg ρ U _)]
  exact Finset.prod_congr rfl fun t _ => basisLaw_singleton ρ U _

theorem kernel_apply {s : ℕ} (ρ : State d) (U : Unitary d)
    (S : Set (Unitary d × (Fin s → Fin d))) (hS : MeasurableSet S) :
    (fixedLaw ρ.val U s).map (fun a => (U,a)) S =
      ∑ a, ENNReal.ofReal (∏ t, basisProb ρ.val U (a t)) * S.indicator 1 (U,a) := by
  rw [Measure.map_apply measurable_prodMk_left hS]
  conv_lhs => rw [← Measure.sum_smul_dirac (fixedLaw ρ.val U s)]
  rw [Measure.sum_apply _ (measurable_prodMk_left hS), tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, fixed_singleton,
    Measure.dirac_apply' _ (measurable_prodMk_left hS)]
  congr 1

theorem Gmeas {s : ℕ} (ρ : State d) (S : Set (Unitary d × (Fin s → Fin d))) (hS : MeasurableSet S) :
    Measurable (fun U : Unitary d =>
      ∑ a, ENNReal.ofReal (∏ t, basisProb ρ.val U (a t)) * S.indicator 1 (U,a)) := by
  refine Finset.measurable_sum _ fun a _ => ?_
  refine (ENNReal.measurable_ofReal.comp (w_meas ρ.val a)).mul ?_
  exact (measurable_const.indicator hS).comp measurable_prodMk_right

theorem kernel_meas {s : ℕ} (ρ : State d) :
    Measurable (fun U : Unitary d => (fixedLaw ρ.val U s).map (fun a => (U,a))) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp_rw [kernel_apply ρ _ S hS]
  exact Gmeas ρ S hS

theorem block_prob {s : ℕ} (H : HaarBasis d) (ρ : State d) :
    IsProbabilityMeasure (blockLaw H ρ.val s) := by
  have := H.probability
  constructor
  rw [blockLaw, Measure.bind_apply MeasurableSet.univ (kernel_meas ρ).aemeasurable]
  have : ∀ U : Unitary d, (fixedLaw ρ.val U s).map (fun a => (U,a)) Set.univ = 1 := by
    intro U
    have := fixed_prob (s := s) ρ U
    rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ]
    simp
  simp [this]

theorem block_apply {s : ℕ} (H : HaarBasis d) (ρ : State d)
    (S : Set (Unitary d × (Fin s → Fin d))) (hS : MeasurableSet S) :
    blockLaw H ρ.val s S = ∫⁻ U, ∑ a, ENNReal.ofReal (∏ t, basisProb ρ.val U (a t)) *
      S.indicator 1 (U,a) ∂H.law := by
  rw [blockLaw, Measure.bind_apply hS (kernel_meas ρ).aemeasurable]
  simp_rw [kernel_apply ρ _ S hS]

/-! ### measurability of basis laws -/

lemma basisProb_expand (ρ : Op d) (U : Unitary d) (i : Fin d) :
    basisProb ρ U i = (∑ k, ∑ j, star (U.val j i) * ρ j k * U.val k i).re := by
  simp [basisProb, Matrix.mul_apply, Finset.sum_mul, Matrix.star_apply]

lemma measurable_entry (j k : Fin d) : Measurable (fun A : Op d => A j k) :=
  (continuous_id.matrix_elem j k).measurable

lemma measurable_basisProb {α : Type*} [MeasurableSpace α] {f : α → Op d} {g : α → Unitary d}
    (hf : Measurable f) (hg : Measurable g) (i : Fin d) :
    Measurable (fun a => basisProb (f a) (g a) i) := by
  simp_rw [basisProb_expand]
  have hU : ∀ j k, Measurable (fun a => (g a).val j k) := fun j k =>
    (measurable_entry j k).comp (measurable_subtype_coe.comp hg)
  refine Complex.measurable_re.comp (Finset.measurable_sum _ fun k _ =>
    Finset.measurable_sum _ fun j _ => ?_)
  exact (((Complex.continuous_conj.measurable.comp (hU j i))).mul ((measurable_entry j k).comp hf)).mul (hU k i)

lemma basisLaw_apply (ρ : Op d) (U : Unitary d) (S : Set (Fin d)) :
    basisLaw ρ U S = ∑ i, ENNReal.ofReal (basisProb ρ U i) * S.indicator 1 i := by
  simp [basisLaw, Finset.sum_apply]

lemma measurable_basisLaw {α : Type*} [MeasurableSpace α] {f : α → Op d} {g : α → Unitary d}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => basisLaw (f a) (g a)) := by
  refine Measure.measurable_of_measurable_coe _ fun S _ => ?_
  simp_rw [basisLaw_apply]
  exact Finset.measurable_sum _ fun i _ =>
    (ENNReal.measurable_ofReal.comp (measurable_basisProb hf hg i)).mul_const _


/-! ### The basis POVM -/

def bEffect (U : Unitary d) (A : Set (Fin d)) : Op d := by
  classical
  exact U.val * diagonal (fun i => if i ∈ A then (1:ℂ) else 0) * star U.val

open Classical in
lemma bEffect_trace (ρ : State d) (U : Unitary d) (A : Set (Fin d)) :
    ((ρ.val * bEffect U A).trace).re = ∑ i, if i ∈ A then basisProb ρ.val U i else 0 := by
  classical
  unfold bEffect basisProb
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

def bornK (U : Unitary d) : Kernel (State d) (Fin d) :=
  ⟨fun ρ => basisLaw ρ.val U, measurable_basisLaw measurable_subtype_coe measurable_const⟩

lemma bornK_apply (U : Unitary d) (ρ : State d) : bornK U ρ = basisLaw ρ.val U := rfl

def bPOVM (U : Unitary d) : POVM d (Fin d) where
  effect := bEffect U
  positive A _ := by
    classical
    unfold bEffect
    have hD : (diagonal (fun i => if i ∈ A then (1:ℂ) else 0)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; split_ifs <;> simp
    have := hD.mul_mul_conjTranspose_same U.val
    simpa [Matrix.star_eq_conjTranspose] using this
  total := by
    unfold bEffect
    simp only [Set.mem_univ, if_true]
    rw [Matrix.diagonal_one, Matrix.mul_one]
    exact Matrix.mem_unitaryGroup_iff.mp U.2
  born := bornK U
  markov := ⟨fun ρ => by rw [bornK_apply]; exact basisLaw_prob ρ U⟩
  born_eq ρ A _ := by
    classical
    rw [bornK_apply, basisLaw_apply, bEffect_trace, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A <;> simp [hi]
    · intro i _; split_ifs
      · exact q_nonneg ρ U i
      · exact le_refl _

/-! ### The protocol -/

def blk {B : ℕ} (hB : 0 < B) (s t : ℕ) : Fin B := if h : t / s < B then ⟨t / s, h⟩ else ⟨0, hB⟩

lemma blk_fpf {B s : ℕ} (hB : 0 < B) (b : Fin B) (k : Fin s) :
    blk hB s (finProdFinEquiv (b, k)) = b := by
  have hs : 0 < s := Fin.pos k
  have h1 : ((finProdFinEquiv (b, k) : Fin (B*s)) : ℕ) / s = b := by
    rw [finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt k.isLt, zero_add]
  unfold blk
  rw [dif_pos (by rw [h1]; exact b.isLt)]
  exact Fin.ext h1

def getO (hd : 0 < d) : Unit ⊕ Fin d → Fin d := Sum.elim (fun _ => ⟨0, hd⟩) id

lemma measurable_getO (hd : 0 < d) : Measurable (getO hd) :=
  Measurable.sumElim measurable_const measurable_id

def extract (hd : 0 < d) {B s : ℕ} (h : (Fin B → Unitary d) × (ℕ → (Unit ⊕ Fin d))) :
    Fin B → Unitary d × (Fin s → Fin d) :=
  fun b => (h.1 b, fun k => getO hd (h.2 (finProdFinEquiv (b, k))))

lemma measurable_extract (hd : 0 < d) {B s : ℕ} : Measurable (extract hd (B := B) (s := s)) := by
  refine measurable_pi_lambda _ fun b => ?_
  refine ((measurable_pi_apply b).comp measurable_fst).prodMk ?_
  exact measurable_pi_lambda _ fun k =>
    (measurable_getO hd).comp ((measurable_pi_apply _).comp measurable_snd)

lemma measurable_batchEstimate {B s : ℕ} :
    Measurable (batchEstimate (d := d) (B := B) (s := s)) := by
  unfold batchEstimate
  refine Measurable.div_const (Finset.measurable_sum _ fun b _ => ?_) _
  exact (measurable_const.mul ((measurable_of_countable (collision (d := d) (s := s))).comp
    (measurable_snd.comp (measurable_pi_apply b)))).sub measurable_const

def stepKer {B : ℕ} (hB : 0 < B) (s t : ℕ) :
    Kernel (State d × ((Fin B → Unitary d) × (ℕ → (Unit ⊕ Fin d)))) (Fin d) :=
  ⟨fun p => basisLaw p.1.val (p.2.1 (blk hB s t)),
    measurable_basisLaw (measurable_subtype_coe.comp measurable_fst)
      ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))⟩

abbrev proto (hd : 0 < d) (H : HaarBasis d) {B : ℕ} (hB : 0 < B) (s : ℕ) : Protocol d where
  Seed := Fin B → Unitary d
  Outcome := Fin d
  seedMS := inferInstance
  outcomeMS := inferInstance
  seedLaw := Measure.pi (fun _ => H.law)
  seed_probability := by have := H.probability; infer_instance
  measurement t h := bPOVM (h.1 (blk hB s t))
  step t := stepKer hB s t
  step_markov t := ⟨fun p => basisLaw_prob p.1 _⟩
  step_eq t ρ h := rfl
  output h := batchEstimate (extract hd (s := s) h)
  measurable_output := measurable_batchEstimate.comp (measurable_extract hd)

lemma proto_nonadaptive (hd : 0 < d) (H : HaarBasis d) {B : ℕ} (hB : 0 < B) (s : ℕ) :
    IsNonadaptive (proto hd H hB s) := fun _ _ _ _ => rfl


/-! ### Identification of the transcript law with `batchesLaw` -/

lemma lintegral_pi_prod {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (g : ι → X → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ r, ∏ i, g i (r i) ∂(Measure.pi (fun _ : ι => μ)) = ∏ i, ∫⁻ x, g i x ∂μ := by
  have h := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun i (r : ι → X) => g i (r i))
    (iIndepFun_pi (μ := fun _ : ι => μ) (X := g) (fun i => (hg i).aemeasurable))
    (fun i => (hg i).comp (measurable_pi_apply i))
  rw [h]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact (measurePreserving_eval (fun _ : ι => μ) i).lintegral_comp (hg i)

def eqv (B s : ℕ) : (Fin B → Fin s → Fin d) ≃ (Fin (B*s) → Fin d) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))

lemma eqv_apply {B s : ℕ} (Y : Fin B → Fin s → Fin d) (b : Fin B) (k : Fin s) :
    eqv B s Y (finProdFinEquiv (b,k)) = Y b k := by
  simp [eqv]

lemma emb_apply {O : Type} (n : ℕ) (y : Fin n → O) (i : Fin n) : emb n y i = Sum.inr (y i) := by
  unfold emb
  rw [dif_pos i.isLt]

lemma extract_emb (hd : 0 < d) {B s : ℕ} (r : Fin B → Unitary d) (y : Fin (B*s) → Fin d) :
    extract hd (B := B) (s := s) (r, emb (B*s) y) =
      fun b => (r b, fun k => y (finProdFinEquiv (b,k))) := by
  funext b
  simp only [extract]
  congr 1
  funext k
  rw [emb_apply]
  rfl

lemma indicator_pi {ι : Type*} [Fintype ι] {α : ι → Type*} (S : ∀ i, Set (α i)) (x : ∀ i, α i) :
    (Set.univ.pi S).indicator (1 : (∀ i, α i) → ℝ≥0∞) x = ∏ i, (S i).indicator 1 (x i) := by
  classical
  by_cases h : x ∈ Set.univ.pi S
  · rw [Set.indicator_of_mem h]
    have : ∀ i, x i ∈ S i := fun i => h i (Set.mem_univ i)
    simp [Set.indicator_of_mem (this _)]
  · rw [Set.indicator_of_notMem h]
    have : ∃ i, x i ∉ S i := by
      by_contra hc; push Not at hc; exact h (fun i _ => hc i)
    obtain ⟨i, hi⟩ := this
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm

def kap (ρ : State d) {B : ℕ} (hB : 0 < B) (s t : ℕ) : Kernel (Fin B → Unitary d) (Fin d) :=
  ⟨fun r => basisLaw ρ.val (r (blk hB s t)),
    measurable_basisLaw measurable_const (measurable_pi_apply _)⟩

theorem law_eq (hd : 0 < d) (H : HaarBasis d) {B : ℕ} (hB : 0 < B) (s : ℕ) (ρ : State d) :
    (transcriptLaw (proto hd H hB s) ρ (B*s)).map (extract hd (B := B) (s := s)) =
      batchesLaw H ρ.val B s := by
  have := H.probability
  have : ∀ b : Fin B, IsProbabilityMeasure ((fun _ : Fin B => blockLaw H ρ.val s) b) :=
    fun _ => block_prob (s := s) H ρ
  symm
  refine Measure.pi_eq (fun S hS => ?_)
  have hT := (measurable_extract hd (B := B) (s := s)) (MeasurableSet.univ_pi hS)
  rw [Measure.map_apply (measurable_extract hd) (MeasurableSet.univ_pi hS),
    ← lintegral_indicator_one hT]
  rw [lintegral_transcript (proto hd H hB s) ρ (kap ρ hB s) (fun t h => rfl) (B*s) _
    (measurable_one.indicator hT)]
  have hb : ∀ i, blockLaw H ρ.val s (S i) = ∫⁻ U, ∑ a, ENNReal.ofReal
      (∏ t, basisProb ρ.val U (a t)) * (S i).indicator 1 (U,a) ∂H.law :=
    fun i => block_apply H ρ (S i) (hS i)
  simp_rw [hb]
  rw [← lintegral_pi_prod H.law _ (fun b => Gmeas ρ (S b) (hS b))]
  simp_rw [Fintype.prod_sum]
  rw [lintegral_finsetSum]
  swap
  · intro Y _
    exact Finset.measurable_prod _ fun b _ =>
      ((ENNReal.measurable_ofReal.comp (w_meas ρ.val (Y b))).mul
        ((measurable_const.indicator (hS b)).comp measurable_prodMk_right)).comp
        (measurable_pi_apply b)
  refine (Fintype.sum_equiv (eqv B s) _ _ (fun Y => ?_)).symm
  congr 1
  funext r
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [ENNReal.ofReal_prod_of_nonneg (fun t _ => q_nonneg ρ _ _)]
    refine Finset.prod_congr rfl fun k _ => ?_
    show ENNReal.ofReal _ = basisLaw ρ.val (r (blk hB s (finProdFinEquiv (b,k))))
      {eqv B s Y (finProdFinEquiv (b,k))}
    rw [blk_fpf, eqv_apply, basisLaw_singleton]
  · have key : ∀ x : (Fin B → Unitary d) × (ℕ → (Unit ⊕ Fin d)),
        (extract hd (B := B) (s := s) ⁻¹' Set.univ.pi S).indicator
        (1 : ((Fin B → Unitary d) × (ℕ → (Unit ⊕ Fin d))) → ℝ≥0∞) x =
        (Set.univ.pi S).indicator (1 : (Fin B → Unitary d × (Fin s → Fin d)) → ℝ≥0∞)
          (extract hd x) := by
      intro x
      by_cases h : extract hd x ∈ Set.univ.pi S
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.mpr h)]; rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (Set.mem_preimage.mp h'))]
    rw [key, extract_emb, indicator_pi]
    simp_rw [eqv_apply]



instance unitary_compact : CompactSpace (Unitary d) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hcl : IsClosed (Unitary d : Set (Op d)) := isClosed_unitary
  have hsub : (Unitary d : Set (Op d)) ⊆
      (Set.univ.pi (fun _ : Fin d => Set.univ.pi (fun _ : Fin d => Metric.closedBall (0:ℂ) 1)) :
        Set (Fin d → Fin d → ℂ)) := by
    intro U hU i _ j _
    simpa using entry_norm_bound_of_unitary hU i j
  exact (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall (0:ℂ) 1))
    ).of_isClosed_subset hcl hsub

def haarB (d : ℕ) : HaarBasis d where
  law := Measure.haarMeasure ⊤
  probability := ⟨by
    rw [← TopologicalSpace.PositiveCompacts.coe_top]; exact Measure.haarMeasure_self⟩
  invariant U := MeasureTheory.map_mul_left_eq_self _ U



theorem powerSum_conj (V : Op d) (hV : V * star V = 1) (f : Fin d → ℝ) (k : ℕ) :
    powerSum (V * diagonal (fun i => (f i : ℂ)) * star V) k = ∑ i, f i ^ k := by
  have hV' : star V * V = 1 := by
    exact mul_eq_one_comm.mp hV
  have hpow : ∀ n : ℕ, (V * diagonal (fun i => (f i : ℂ)) * star V) ^ n =
      V * diagonal (fun i => ((f i ^ n : ℝ) : ℂ)) * star V := by
    intro n
    induction n with
    | zero => simp [hV]
    | succ n ih =>
      rw [pow_succ, ih]
      calc V * diagonal (fun i => ((f i ^ n : ℝ) : ℂ)) * star V * (V * diagonal (fun i => (f i : ℂ)) * star V)
          = V * (diagonal (fun i => ((f i ^ n : ℝ) : ℂ)) * (star V * V) * diagonal (fun i => (f i : ℂ))) * star V := by
            simp only [Matrix.mul_assoc]
        _ = V * diagonal (fun i => ((f i ^ (n+1) : ℝ) : ℂ)) * star V := by
            rw [hV', Matrix.mul_one, diagonal_mul_diagonal]
            congr 3; funext i; push_cast; ring
  unfold powerSum
  rw [hpow, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV', Matrix.one_mul, trace_diagonal]
  simp only [Complex.re_sum]; refine Finset.sum_congr rfl fun i _ => ?_; exact Complex.ofReal_re _

theorem spectral (ρ : State d) :
    ∃ V : Op d, V * star V = 1 ∧ ∃ l : Fin d → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
      ρ.val = V * diagonal (fun i => (l i : ℂ)) * star V ∧
      centered ρ.val = V * diagonal (fun i => ((l i - 1 / (d:ℝ) : ℝ) : ℂ)) * star V := by
  have hH : ρ.val.IsHermitian := ρ.2.1.isHermitian
  refine ⟨(hH.eigenvectorUnitary : Op d), ?_, hH.eigenvalues, ρ.2.1.eigenvalues_nonneg, ?_, ?_, ?_⟩
  · exact Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  · have h1 := hH.trace_eq_sum_eigenvalues
    rw [ρ.2.2] at h1
    have := congrArg Complex.re h1
    simpa [Complex.re_sum] using this.symm
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  · have hsp := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    have hV : (hH.eigenvectorUnitary : Op d) * star (hH.eigenvectorUnitary : Op d) = 1 :=
      Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    have hD : diagonal (fun i => ((hH.eigenvalues i - 1/(d:ℝ) : ℝ) : ℂ)) =
        diagonal (fun i => (hH.eigenvalues i : ℂ)) - (1/(d:ℝ)) • (1 : Op d) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal, hij]
    rw [hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV,
      centered]
    congr 1

theorem purity_facts (hd : 0 < d) (ρ : State d) :
    excess ρ.val = powerSum ρ.val 2 - 1 / (d:ℝ) ∧ 0 ≤ excess ρ.val := by
  obtain ⟨V, hV, l, _, hl1, hρ, hc⟩ := spectral ρ
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  unfold excess
  have hP : powerSum ρ.val 2 = ∑ i, l i ^ 2 := by rw [hρ, powerSum_conj V hV]
  rw [hc, powerSum_conj V hV, hP]
  refine ⟨?_, Finset.sum_nonneg fun i _ => sq_nonneg _⟩
  have : ∀ i, (l i - 1/(d:ℝ))^2 = l i^2 - 2/(d:ℝ) * l i + 1/(d:ℝ)^2 := fun i => by ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hl1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- the variance-bound arithmetic -/
theorem var_arith (D b t ε P2 e V : ℝ) (hD : 0 < D) (hb : 0 < b) (ht : 0 < t) (hε : 0 < ε)
    (hP : 1 ≤ D * P2) (he0 : 0 ≤ e) (heP : e ≤ P2)
    (h1 : 108 * D^3 ≤ ε^2 * b * t^2) (h2 : 108 * D ≤ ε^2 * b * t) (h3 : 36 ≤ D * ε^2 * b)
    (hV : V ≤ (1 / b) * (12 * D / t^2 + 12 * e / t + 4 * e^2 / D)) :
    V / (ε * P2)^2 ≤ 1/3 := by
  have hP2 : 0 < P2 := by
    by_contra h; push Not at h; nlinarith
  have hQ : 0 < (ε * P2)^2 := by positivity
  rw [div_le_iff₀ hQ]
  have T1 : 12 * D / t^2 ≤ ε^2 * P2^2 * b / 9 := by
    rw [div_le_iff₀ (by positivity)]
    have : ε^2 * b * t^2 * (D * P2)^2 ≥ 108 * D^3 * 1 := by
      have h11 : (1:ℝ) ≤ (D * P2)^2 := by nlinarith
      exact mul_le_mul h1 h11 (by norm_num) (by positivity)
    have k : 108 * D ≤ ε^2 * P2^2 * b * t^2 := by
      have hD2 : 0 < D^2 := by positivity
      refine le_of_mul_le_mul_right ?_ hD2
      have e1 : ε^2 * b * t^2 * (D * P2)^2 = ε^2 * P2^2 * b * t^2 * D^2 := by ring
      have e2 : 108 * D^3 * 1 = 108 * D * D^2 := by ring
      linarith
    have e3 : ε^2 * P2^2 * b / 9 * t^2 = (ε^2 * P2^2 * b * t^2) / 9 := by ring
    linarith
  have T2 : 12 * e / t ≤ ε^2 * P2^2 * b / 9 := by
    rw [div_le_iff₀ ht]
    have : ε^2 * b * t * (D * P2) ≥ 108 * D * 1 := mul_le_mul h2 hP (by norm_num) (by positivity)
    have h4 : 12 * e ≤ 12 * P2 := by linarith
    have h5 : 108 * P2 ≤ ε^2 * P2^2 * b * t := by nlinarith
    nlinarith
  have T3 : 4 * e^2 / D ≤ ε^2 * P2^2 * b / 9 := by
    rw [div_le_iff₀ hD]
    have h4 : e^2 ≤ P2^2 := by nlinarith
    nlinarith
  have hsum : 12 * D / t^2 + 12 * e / t + 4 * e^2 / D ≤ ε^2 * P2^2 * b / 3 := by linarith
  calc V ≤ (1 / b) * (12 * D / t^2 + 12 * e / t + 4 * e^2 / D) := hV
    _ ≤ (1 / b) * (ε^2 * P2^2 * b / 3) := by gcongr
    _ = 1/3 * (ε * P2)^2 := by field_simp

theorem caseA (D u ε s : ℝ) (hD : 2 ≤ D) (hu : u^2 = D) (hu1 : 1 ≤ u) (hε : 0 < ε) (hε4 : ε ≤ 1/4)
    (hεu : 1 ≤ ε * u) (hs : 108 * D * u / ε ≤ s) (hs' : s < 108 * D * u / ε + 1) :
    108 * D^3 ≤ ε^2 * 108 * s^2 ∧ 108 * D ≤ ε^2 * 108 * s ∧ 36 ≤ D * ε^2 * 108 ∧
      108 * s ≤ 30000 * (D * u / ε) ∧ 2 ≤ s := by
  have hes : 108 * D * u ≤ ε * s := by
    rw [div_le_iff₀ hε] at hs; linarith
  have hDu : 1 ≤ D * u / ε := by
    rw [le_div_iff₀ hε]; nlinarith
  have hD3 : D^3 = D * u^2 * D := by rw [hu]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : (108 * D * u)^2 ≤ (ε * s)^2 := by
      have : 0 ≤ 108 * D * u := by positivity
      gcongr
    nlinarith
  · have : 108 * D * u * ε ≤ ε * s * ε := mul_le_mul_of_nonneg_right hes hε.le
    nlinarith
  · have : 1 ≤ (ε * u)^2 := by nlinarith
    nlinarith
  · have : 108 * D * u / ε = 108 * (D * u / ε) := by ring
    nlinarith
  · have : 108 * D * u / ε = 108 * (D * u / ε) := by ring
    nlinarith

theorem caseB (D u ε B : ℝ) (hD : 2 ≤ D) (hu : u^2 = D) (hu1 : 1 ≤ u) (hε : 0 < ε)
    (hεu : ε * u < 1) (hB : 108 / (D * ε^2) ≤ B) (hB' : B < 108 / (D * ε^2) + 1) :
    108 * D^3 ≤ ε^2 * B * (108 * D^2)^2 ∧ 108 * D ≤ ε^2 * B * (108 * D^2) ∧ 36 ≤ D * ε^2 * B ∧
      B * (108 * D^2) ≤ 30000 * (D / ε^2) := by
  have hDe : 0 < D * ε^2 := by positivity
  have hDe1 : D * ε^2 < 1 := by
    have : D * ε^2 = (ε * u)^2 := by rw [← hu]; ring
    have h0 : 0 < ε * u := by positivity
    rw [this]; nlinarith
  have hBD : 108 ≤ D * ε^2 * B := by
    rw [div_le_iff₀ hDe] at hB; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : ε^2 * B * (108 * D^2)^2 = (D * ε^2 * B) * (108^2 * D^3) := by ring
    rw [this]; nlinarith
  · have : ε^2 * B * (108 * D^2) = (D * ε^2 * B) * (108 * D) := by ring
    rw [this]; nlinarith
  · linarith
  · have h1 : 1 < 108 / (D * ε^2) := by rw [lt_div_iff₀ hDe]; linarith
    have h2 : B ≤ 2 * (108 / (D * ε^2)) := by linarith
    have h3 : B * (108 * D^2) ≤ 2 * (108 / (D * ε^2)) * (108 * D^2) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : 2 * (108 / (D * ε^2)) * (108 * D^2) = 23328 * (D / ε^2) := by
      field_simp; ring
    have h5 : 0 ≤ D / ε^2 := by positivity
    linarith


/-! ### Success via Chebyshev -/

theorem succeeds_of (hd2 : 2 ≤ d) (H : HaarBasis d) {B : ℕ} (hB : 0 < B) {s : ℕ} (hs : 2 ≤ s)
    (ε : ℝ) (hε : 0 < ε)
    (h1 : 108 * (d:ℝ)^3 ≤ ε^2 * B * (s:ℝ)^2) (h2 : 108 * (d:ℝ) ≤ ε^2 * B * s)
    (h3 : 36 ≤ (d:ℝ) * ε^2 * B) :
    Succeeds (proto (by omega : 0 < d) H hB s) (B*s) ε := by
  have hd0 : 0 < d := by omega
  intro ρ
  have hE : MeasurableSet {a : Fin B → Unitary d × (Fin s → Fin d) |
      |batchEstimate a - powerSum ρ.val 2| ≤ ε * powerSum ρ.val 2} :=
    measurableSet_le ((measurable_batchEstimate.sub_const _).abs) measurable_const
  have hset : {h | |(proto hd0 H hB s).output h - powerSum ρ.val 2| ≤ ε * powerSum ρ.val 2} =
      extract hd0 (B := B) (s := s) ⁻¹'
        {a | |batchEstimate a - powerSum ρ.val 2| ≤ ε * powerSum ρ.val 2} := rfl
  rw [hset, ← Measure.map_apply (measurable_extract hd0) hE, law_eq]
  obtain ⟨-, -, hmem, hmean⟩ := haar_averages hd0 (by omega : 1 ≤ B) hs H ρ
  obtain ⟨-, hvar⟩ := uniform_variance hd2 (by omega : 1 ≤ B) hs H ρ
  obtain ⟨hexc, hexc0⟩ := purity_facts hd0 ρ
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd0
  have hd1 : 0 < 1 / (d:ℝ) := by positivity
  have hP : 1 ≤ (d:ℝ) * powerSum ρ.val 2 := by
    have : 1/(d:ℝ) ≤ powerSum ρ.val 2 := by linarith
    rw [div_le_iff₀ hdpos] at this; linarith
  have hP2 : 0 < powerSum ρ.val 2 := by linarith
  have := block_prob (s := s) H ρ
  have : IsProbabilityMeasure (batchesLaw H ρ.val B s) := by unfold batchesLaw; infer_instance
  have hc : 0 < ε * powerSum ρ.val 2 := by positivity
  have hcheb := meas_ge_le_variance_div_sq hmem hc
  rw [hmean] at hcheb
  have hBpos : (0:ℝ) < B := by exact_mod_cast hB
  have hspos : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hV := var_arith d B s ε (powerSum ρ.val 2) (excess ρ.val) _ hdpos hBpos hspos hε hP hexc0
    (by linarith) h1 h2 h3 hvar
  have hF : MeasurableSet {a : Fin B → Unitary d × (Fin s → Fin d) |
      ε * powerSum ρ.val 2 ≤ |batchEstimate a - powerSum ρ.val 2|} :=
    measurableSet_le measurable_const ((measurable_batchEstimate.sub_const _).abs)
  have hle := hcheb.trans (ENNReal.ofReal_le_ofReal hV)
  have hsub : {a : Fin B → Unitary d × (Fin s → Fin d) |
      ε * powerSum ρ.val 2 ≤ |batchEstimate a - powerSum ρ.val 2|}ᶜ ⊆
      {a | |batchEstimate a - powerSum ρ.val 2| ≤ ε * powerSum ρ.val 2} :=
    fun a ha => le_of_lt (not_le.mp (by simpa using ha))
  calc ENNReal.ofReal (2/3) = 1 - ENNReal.ofReal (1/3) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
    _ ≤ 1 - _ := tsub_le_tsub_left hle 1
    _ = _ := (prob_compl_eq_one_sub hF).symm
    _ ≤ _ := measure_mono hsub

end NonadUpAux

open NonadUpAux in
theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
  ∃ (N : ℕ) (P : Protocol d), IsNonadaptive P ∧ Succeeds P N ε ∧
    (N : ℝ) ≤ C * max ((d : ℝ)*Real.sqrt d/ε) ((d : ℝ)/ε^2) := by
  refine ⟨30000, by norm_num, fun d hd ε hε hε4 => ?_⟩
  have hd0 : 0 < d := by omega
  have hu : (Real.sqrt d)^2 = d := Real.sq_sqrt (by positivity)
  have hu1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ d))
  have hD : (2:ℝ) ≤ d := by exact_mod_cast hd
  by_cases hc : 1 ≤ ε * Real.sqrt d
  · have hx : 0 ≤ 108 * (d:ℝ) * Real.sqrt d / ε := by positivity
    have hs1 := Nat.le_ceil (108 * (d:ℝ) * Real.sqrt d / ε)
    have hs2 := Nat.ceil_lt_add_one hx
    obtain ⟨a1, a2, a3, a4, a5⟩ := caseA d (Real.sqrt d) ε _ hD hu hu1 hε hε4 hc hs1 hs2
    have hs : 2 ≤ ⌈108 * (d:ℝ) * Real.sqrt d / ε⌉₊ := by exact_mod_cast a5
    refine ⟨108 * ⌈108 * (d:ℝ) * Real.sqrt d / ε⌉₊,
      proto hd0 (haarB d) (by norm_num : 0 < 108) ⌈108 * (d:ℝ) * Real.sqrt d / ε⌉₊,
      proto_nonadaptive _ _ _ _, ?_, ?_⟩
    · exact succeeds_of hd (haarB d) (by norm_num) hs ε hε (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
    · push_cast
      calc (108:ℝ) * ⌈108 * (d:ℝ) * Real.sqrt d / ε⌉₊ ≤ 30000 * ((d:ℝ) * Real.sqrt d / ε) := a4
        _ ≤ _ := by gcongr; exact le_max_left _ _
  · push Not at hc
    have hx : 0 ≤ 108 / ((d:ℝ) * ε^2) := by positivity
    have hB1 := Nat.le_ceil (108 / ((d:ℝ) * ε^2))
    have hB2 := Nat.ceil_lt_add_one hx
    have hBpos : 0 < ⌈108 / ((d:ℝ) * ε^2)⌉₊ := Nat.ceil_pos.mpr (by positivity)
    obtain ⟨a1, a2, a3, a4⟩ := caseB d (Real.sqrt d) ε _ hD hu hu1 hε hc hB1 hB2
    have hs : 2 ≤ 108 * d^2 := by
      have : 1 ≤ d^2 := Nat.one_le_pow _ _ hd0
      omega
    refine ⟨⌈108 / ((d:ℝ) * ε^2)⌉₊ * (108 * d^2),
      proto hd0 (haarB d) hBpos (108 * d^2), proto_nonadaptive _ _ _ _, ?_, ?_⟩
    · exact succeeds_of hd (haarB d) hBpos hs ε hε (by push_cast; linarith)
        (by push_cast; linarith) (by linarith)
    · push_cast
      calc (⌈108 / ((d:ℝ) * ε^2)⌉₊ : ℝ) * (108 * (d:ℝ)^2) ≤ 30000 * ((d:ℝ) / ε^2) := a4
        _ ≤ _ := by gcongr; exact le_max_right _ _
