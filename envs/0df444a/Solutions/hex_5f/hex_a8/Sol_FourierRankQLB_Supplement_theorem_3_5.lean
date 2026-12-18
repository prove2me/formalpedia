-- Prove2me | solution 1 for FourierRankQLB.Supplement.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:15:10.222485+00:00
-- url     : https://prove2.me/submissions/38dd345a-9768-4798-a318-566a6ca2365d

import Mathlib
import Definitions.hex_cc.hex_85.Def_FourierRankQLB_Supplement_matPhaseOracle
import Definitions.hex_a2.hex_15.Def_FourierRankQLB_Supplement_dirOracles
import Definitions.hex_f3.hex_53.Def_FourierRankQLB_QueryAlg_outcomeProb
import Definitions.hex_fe.hex_ff.Def_FourierRankQLB_boolSign
import Definitions.hex_04.hex_4c.Def_FourierRankQLB_haarO
import Theorems.hex_13.hex_8d.Thm_FourierRankQLB_theorem_3_3
import Theorems.hex_6e.hex_06.Thm_FourierRankQLB_lemma_3_4

set_option autoImplicit false

open MeasureTheory

namespace FourierRankQLB.Aux35

open FourierRankQLB

instance instSCMat (n : ℕ) : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))

instance instPMMat (n : ℕ) : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin n) (Fin n) ℝ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin n → ℝ))

instance instSCOd (n : ℕ) : SecondCountableTopology (Od n) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

instance instPMOd (n : ℕ) : TopologicalSpace.PseudoMetrizableSpace (Od n) :=
  Topology.IsInducing.subtypeVal.pseudoMetrizableSpace

section ChiFacts

variable {n : ℕ}

theorem chi_mul (A B : Matrix (Fin n) (Fin n) ℝ) (Q : Od n) : chi A Q * chi B Q = chi (A + B) Q := by
  unfold chi
  rw [← Complex.exp_add]
  congr 1
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
  push_cast
  ring

theorem norm_chi (A : Matrix (Fin n) (Fin n) ℝ) (Q : Od n) : ‖chi A Q‖ = 1 := by
  unfold chi
  rw [Complex.norm_exp]
  simp

theorem chi_zero (Q : Od n) : chi (0 : Matrix (Fin n) (Fin n) ℝ) Q = 1 := by
  unfold chi
  simp

theorem chi_eq_sum (A : Matrix (Fin n) (Fin n) ℝ) (Q : Od n) :
    chi A Q = Complex.exp (Complex.I * ((∑ i, ∑ j, A j i * (Q : Matrix (Fin n) (Fin n) ℝ) j i : ℝ) : ℂ)) := by
  unfold chi
  congr 3

theorem measurable_chi {Y : Type} (M : Y → Matrix (Fin n) (Fin n) ℝ) [MeasurableSpace Y]
    (hM : ∀ i j, Measurable fun y => M y i j) :
    Measurable (fun p : Od n × Y => chi (M p.2) p.1) := by
  simp only [chi_eq_sum]
  apply Measurable.cexp
  apply Measurable.const_mul
  apply Measurable.complex_ofReal
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  apply Measurable.mul
  · exact (hM j i).comp measurable_snd
  · have hc : Continuous fun Q : Od n => (Q : Matrix (Fin n) (Fin n) ℝ) j i :=
      (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)
    exact hc.measurable.comp measurable_fst

theorem continuous_chi_pi (Ξ : Matrix (Fin n) (Fin n) ℝ) (Q : Od n) :
    Continuous (fun A : Fin n → Fin n → ℝ => chi (Ξ + Matrix.of A) Q) := by
  simp only [chi_eq_sum]
  apply Continuous.cexp
  apply Continuous.mul continuous_const
  apply Complex.continuous_ofReal.comp
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  apply Continuous.mul _ continuous_const
  simp only [Matrix.add_apply, Matrix.of_apply]
  fun_prop

end ChiFacts

section MulOp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem memLp_mul (c : α → ℂ) (hc : Measurable c) (h1 : ∀ a, ‖c a‖ = 1) (f : Lp K 2 μ) :
    MemLp (fun a => c a • (f : α → K) a) 2 μ :=
  MemLp.of_le (Lp.memLp f) (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun a => by rw [norm_smul, h1, one_mul])

/-- Multiplication by a unimodular measurable function. -/
noncomputable def mulL (c : α → ℂ) (hc : Measurable c) (h1 : ∀ a, ‖c a‖ = 1) :
    Lp K 2 μ →ₗᵢ[ℂ] Lp K 2 μ where
  toFun f := (memLp_mul c hc h1 f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_mul c hc h1 (f + g)), Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_mul c hc h1 f).toLp _) ((memLp_mul c hc h1 g).toLp _),
      MemLp.coeFn_toLp (memLp_mul c hc h1 f), MemLp.coeFn_toLp (memLp_mul c hc h1 g)]
      with a e1 e2 e3 e4 e5
    rw [e1, e3, Pi.add_apply, e4, e5, e2, Pi.add_apply, smul_add]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_mul c hc h1 (z • f)), Lp.coeFn_smul z f,
      Lp.coeFn_smul z ((memLp_mul c hc h1 f).toLp _), MemLp.coeFn_toLp (memLp_mul c hc h1 f)]
      with a e1 e2 e3 e4
    rw [e1, RingHom.id_apply, e3, Pi.smul_apply, e4, e2, Pi.smul_apply, smul_comm]
  norm_map' f := by
    show ‖(memLp_mul c hc h1 f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards with a
    rw [norm_smul, h1, one_mul]

theorem mulL_coeFn (c : α → ℂ) (hc : Measurable c) (h1 : ∀ a, ‖c a‖ = 1) (f : Lp K 2 μ) :
    (mulL c hc h1 f : α → K) =ᵐ[μ] fun a => c a • (f : α → K) a :=
  MemLp.coeFn_toLp (memLp_mul c hc h1 f)

theorem mulL_mulL (c d : α → ℂ) (hc : Measurable c) (h1 : ∀ a, ‖c a‖ = 1)
    (hd : Measurable d) (h1' : ∀ a, ‖d a‖ = 1) (hcd : ∀ a, c a * d a = 1) (f : Lp K 2 μ) :
    mulL c hc h1 (mulL d hd h1' f) = f := by
  apply Lp.ext
  filter_upwards [mulL_coeFn c hc h1 (mulL d hd h1' f), mulL_coeFn d hd h1' f] with a e1 e2
  rw [e1, e2, smul_smul, hcd, one_smul]

end MulOp

section More

variable {n : ℕ}

theorem mrank_add_le (A B : Matrix (Fin n) (Fin n) ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have h1 : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    have : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      simp [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    rw [this]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono h1).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem mrank_neg (A : Matrix (Fin n) (Fin n) ℝ) : (-A).rank = A.rank := by
  unfold Matrix.rank
  have h : LinearMap.range (-A).mulVecLin = LinearMap.range A.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨-x, ?_⟩
      simp [Matrix.mulVecLin_apply, Matrix.neg_mulVec, Matrix.mulVec_neg]
    · rintro _ ⟨x, rfl⟩
      refine ⟨-x, ?_⟩
      simp [Matrix.mulVecLin_apply, Matrix.neg_mulVec, Matrix.mulVec_neg]
  rw [h]

theorem chi_neg_mul (A : Matrix (Fin n) (Fin n) ℝ) (Q : Od n) : chi A Q * chi (-A) Q = 1 := by
  rw [chi_mul, add_neg_cancel, chi_zero]

theorem continuous_chi_Q (A : Matrix (Fin n) (Fin n) ℝ) : Continuous (chi A) := by
  unfold chi
  have : Continuous fun Q : Od n => (Q : Matrix (Fin n) (Fin n) ℝ) := continuous_subtype_val
  fun_prop

end More

section UOp

variable {n : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem meas_y (M : Y → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable fun y => M y i j) (Q : Od n) :
    Measurable fun y => chi (M y) Q := by
  simp only [chi_eq_sum]
  apply Measurable.cexp
  apply Measurable.const_mul
  apply Measurable.complex_ofReal
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  exact (hM j i).mul_const _

/-- Multiplication by `χ_{M(y)}(Q)` on `L²(ν; W)`. -/
noncomputable def Um (M : Y → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable fun y => M y i j)
    (Q : Od n) : Lp W 2 ν →ₗᵢ[ℂ] Lp W 2 ν :=
  mulL (fun y => chi (M y) Q) (meas_y M hM Q) (fun y => norm_chi _ _)

theorem Um_coeFn (M : Y → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable fun y => M y i j)
    (Q : Od n) (v : Lp W 2 ν) :
    (Um M hM Q v : Y → W) =ᵐ[ν] fun y => chi (M y) Q • (v : Y → W) y :=
  mulL_coeFn _ _ _ v

/-- Generic dominated convergence for `‖(c_i - c) • v‖₂ → 0`. -/
theorem tendsto_mul_sub {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (c : ι → Y → ℂ) (c₀ : Y → ℂ) (hc : ∀ i, Measurable (c i)) (hc₀ : Measurable c₀)
    (h1 : ∀ i y, ‖c i y‖ = 1) (h1₀ : ∀ y, ‖c₀ y‖ = 1)
    (hlim : ∀ᵐ y ∂ν, Filter.Tendsto (fun i => c i y) l (nhds (c₀ y))) (v : Lp W 2 ν) :
    Filter.Tendsto (fun i => eLpNorm (fun y => (c i y - c₀ y) • (v : Y → W) y) 2 ν) l (nhds 0) := by
  have hvm : StronglyMeasurable (v : Y → W) := Lp.stronglyMeasurable v
  have hlin : Filter.Tendsto (fun i => ∫⁻ y, ‖(c i y - c₀ y) • (v : Y → W) y‖ₑ ^ (2 : ℝ) ∂ν) l
      (nhds 0) := by
    have hbd : ∫⁻ y, (2 * ‖(v : Y → W) y‖ₑ) ^ (2 : ℝ) ∂ν ≠ ⊤ := by
      have hlt := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
        (Lp.memLp v).eLpNorm_lt_top
      simp only [ENNReal.toReal_ofNat] at hlt
      have e : ∀ y, (2 * ‖(v : Y → W) y‖ₑ) ^ (2 : ℝ) = 4 * ‖(v : Y → W) y‖ₑ ^ (2 : ℝ) := by
        intro y
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        congr 1
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
        norm_num
      simp only [e]
      rw [lintegral_const_mul' _ _ (by norm_num)]
      exact ENNReal.mul_ne_top (by norm_num) hlt.ne
    have h0 : (0 : ENNReal) = ∫⁻ _y : Y, (0 : ENNReal) ∂ν := by simp
    rw [h0]
    apply tendsto_lintegral_filter_of_dominated_convergence (fun y => (2 * ‖(v : Y → W) y‖ₑ) ^ (2 : ℝ))
    · filter_upwards with i
      exact (((hc i).sub hc₀).stronglyMeasurable.smul hvm).enorm.pow_const _
    · filter_upwards with i
      filter_upwards with y
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      rw [enorm_smul]
      gcongr
      calc ‖c i y - c₀ y‖ₑ ≤ ‖c i y‖ₑ + ‖c₀ y‖ₑ := enorm_sub_le
        _ = 2 := by
          rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, h1, h1₀]
          norm_num
    · exact hbd
    · filter_upwards [hlim] with y hy
      have hd : Filter.Tendsto (fun i => (c i y - c₀ y) • (v : Y → W) y) l (nhds 0) := by
        have := (hy.sub_const (c₀ y)).smul_const ((v : Y → W) y)
        simpa using this
      have he := (continuous_enorm.tendsto (0 : W)).comp hd
      have hp2 := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _ |>.comp he
      have h00 : (‖(0 : W)‖ₑ) ^ (2 : ℝ) = 0 := by simp
      rw [h00] at hp2
      exact hp2
  have := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp hlin
  simp only [Function.comp_def] at this
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  refine this.congr (fun i => ?_)
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp

theorem Um_cont (M : Y → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable fun y => M y i j)
    (v : Lp W 2 ν) : Continuous fun Q : Od n => Um M hM Q v := by
  rw [continuous_iff_continuousAt]
  intro Q₀
  show Filter.Tendsto _ _ _
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hcongr : ∀ Q, eLpNorm ((Um M hM Q v : Y → W) - (Um M hM Q₀ v : Y → W)) 2 ν =
      eLpNorm (fun y => (chi (M y) Q - chi (M y) Q₀) • (v : Y → W) y) 2 ν := by
    intro Q
    apply eLpNorm_congr_ae
    filter_upwards [Um_coeFn M hM Q v, Um_coeFn M hM Q₀ v] with y e1 e2
    simp only [Pi.sub_apply]
    rw [e1, e2, sub_smul]
  simp only [hcongr]
  apply tendsto_mul_sub (fun Q y => chi (M y) Q) (fun y => chi (M y) Q₀) (fun Q => meas_y M hM Q)
    (meas_y M hM Q₀) (fun _ _ => norm_chi _ _) (fun _ => norm_chi _ _)
  filter_upwards with y
  exact (continuous_chi_Q (M y)).tendsto Q₀

theorem Um_joint (M : Y → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable fun y => M y i j) :
    Continuous fun p : Od n × Lp W 2 ν => Um M hM p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨Q₀, v₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ p : Od n × Lp W 2 ν, ‖Um M hM p.1 p.2 - Um M hM Q₀ v₀‖ ≤
      ‖p.2 - v₀‖ + ‖Um M hM p.1 v₀ - Um M hM Q₀ v₀‖ := by
    intro p
    calc ‖Um M hM p.1 p.2 - Um M hM Q₀ v₀‖ = ‖Um M hM p.1 (p.2 - v₀) + (Um M hM p.1 v₀ - Um M hM Q₀ v₀)‖ := by
          rw [map_sub]; congr 1; abel
      _ ≤ ‖Um M hM p.1 (p.2 - v₀)‖ + ‖Um M hM p.1 v₀ - Um M hM Q₀ v₀‖ := norm_add_le _ _
      _ = ‖p.2 - v₀‖ + ‖Um M hM p.1 v₀ - Um M hM Q₀ v₀‖ := by rw [LinearIsometry.norm_map]
  apply squeeze_zero (fun p => norm_nonneg _) hbound
  rw [show (0 : ℝ) = 0 + 0 by norm_num]
  apply Filter.Tendsto.add
  · have : Filter.Tendsto (fun p : Od n × Lp W 2 ν => p.2) (nhds (Q₀, v₀)) (nhds v₀) :=
      continuous_snd.tendsto _
    exact (tendsto_iff_norm_sub_tendsto_zero.mp this)
  · have h1 := (Um_cont M hM v₀).tendsto Q₀
    have h2 : Filter.Tendsto (fun p : Od n × Lp W 2 ν => Um M hM p.1 v₀) (nhds (Q₀, v₀))
        (nhds (Um M hM Q₀ v₀)) := h1.comp (continuous_fst.tendsto _)
    exact tendsto_iff_norm_sub_tendsto_zero.mp h2

end UOp

section POp

variable {n : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem memLp_P (M : Y → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable fun y => M y i j)
    (Ψ : Lp (Lp W 2 ν) 2 (haarO n)) :
    MemLp (fun Q => Um M hM Q ((Ψ : Od n → Lp W 2 ν) Q)) 2 (haarO n) := by
  have hid : AEStronglyMeasurable (fun Q : Od n => Q) (haarO n) := measurable_id.aestronglyMeasurable
  have h1 : AEStronglyMeasurable (fun Q : Od n => (Q, (Ψ : Od n → Lp W 2 ν) Q)) (haarO n) :=
    hid.prodMk (Lp.aestronglyMeasurable Ψ)
  have hc := Um_joint (W := W) (ν := ν) M hM
  set g : Od n × Lp W 2 ν → Lp W 2 ν := fun p => Um M hM p.1 p.2 with hg
  have h2 : AEStronglyMeasurable (fun Q : Od n => g (Q, (Ψ : Od n → Lp W 2 ν) Q)) (haarO n) :=
    hc.comp_aestronglyMeasurable h1
  exact MemLp.of_le (Lp.memLp Ψ) h2
    (Filter.Eventually.of_forall fun Q => by rw [LinearIsometry.norm_map])

/-- The pointwise application `Ψ ↦ (Q ↦ U_Q Ψ(Q))`. -/
noncomputable def PL (M : Y → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable fun y => M y i j) :
    Lp (Lp W 2 ν) 2 (haarO n) →ₗᵢ[ℂ] Lp (Lp W 2 ν) 2 (haarO n) where
  toFun Ψ := (memLp_P M hM Ψ).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_P M hM (f + g)), Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_P M hM f).toLp _) ((memLp_P M hM g).toLp _),
      MemLp.coeFn_toLp (memLp_P M hM f), MemLp.coeFn_toLp (memLp_P M hM g)]
      with a e1 e2 e3 e4 e5
    rw [e1, e3, Pi.add_apply, e4, e5, e2, Pi.add_apply, map_add]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_P M hM (z • f)), Lp.coeFn_smul z f,
      Lp.coeFn_smul z ((memLp_P M hM f).toLp _), MemLp.coeFn_toLp (memLp_P M hM f)]
      with a e1 e2 e3 e4
    rw [e1, RingHom.id_apply, e3, Pi.smul_apply, e4, e2, Pi.smul_apply, map_smul]
  norm_map' f := by
    show ‖(memLp_P M hM f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards with a
    rw [LinearIsometry.norm_map]

theorem PL_coeFn (M : Y → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable fun y => M y i j)
    (Ψ : Lp (Lp W 2 ν) 2 (haarO n)) :
    (PL M hM Ψ : Od n → Lp W 2 ν) =ᵐ[haarO n] fun Q => Um M hM Q ((Ψ : Od n → Lp W 2 ν) Q) :=
  MemLp.coeFn_toLp (memLp_P M hM Ψ)

theorem toLp_sum' {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} (s : Finset ι) (f : ι → α → E) (hf : ∀ i, MemLp (f i) 2 μ) :
    (memLp_finset_sum' s (fun i _ => hf i)).toLp (∑ i ∈ s, f i) = ∑ i ∈ s, (hf i).toLp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.toLp_zero _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [MemLp.toLp_add (hf i) (memLp_finset_sum' s (fun j _ => hf j)), ih]

theorem memLp_chi_const (X : Matrix (Fin n) (Fin n) ℝ) (v : Lp W 2 ν) :
    MemLp (fun Q : Od n => chi X Q • v) 2 (haarO n) :=
  MemLp.of_bound (((continuous_chi_Q X).smul continuous_const).aestronglyMeasurable) ‖v‖
    (Filter.Eventually.of_forall fun Q => by rw [norm_smul, norm_chi, one_mul])

/-- The generator step: `χ_Ξ(Q) U_Q ξ` lies in `V_{r+1}`. -/
theorem gen_mem2 (M : Y → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable fun y => M y i j)
    (hrk : ∀ y, (M y).rank ≤ 1) (r : ℕ) (Ξ : Matrix (Fin n) (Fin n) ℝ) (hΞ : Ξ.rank ≤ r)
    (ξ : Lp W 2 ν) (F : Lp (Lp W 2 ν) 2 (haarO n))
    (hF : (F : Od n → Lp W 2 ν) =ᵐ[haarO n] fun Q => chi Ξ Q • Um M hM Q ξ) :
    F ∈ VH n (r + 1) (Lp W 2 ν) := by
  classical
  set Mv : Y → (Fin n → Fin n → ℝ) := fun y i j => M y i j with hMv
  have hMvm : Measurable Mv := measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => hM i j))
  set s : Set (Fin n → Fin n → ℝ) := {A | (Matrix.of A).rank ≤ 1} with hs
  have h0 : (0 : Fin n → Fin n → ℝ) ∈ s := by
    simp only [hs, Set.mem_setOf_eq]
    rw [show Matrix.of (0 : Fin n → Fin n → ℝ) = 0 from rfl, Matrix.rank_zero]
    omega
  haveI : TopologicalSpace.SeparableSpace s := inferInstance
  set Mk : ℕ → SimpleFunc Y (Fin n → Fin n → ℝ) := fun k => SimpleFunc.approxOn Mv hMvm s 0 h0 k
    with hMk
  have hpre : ∀ k A, MeasurableSet ((Mk k) ⁻¹' {A}) := fun k A => (Mk k).measurableSet_preimage _
  set vA : ℕ → (Fin n → Fin n → ℝ) → Lp W 2 ν := fun k A =>
    ((Lp.memLp ξ).indicator (hpre k A)).toLp _ with hvA
  set Gfun : ℕ → Od n → Lp W 2 ν := fun k Q =>
    ∑ A ∈ (Mk k).range, chi (Ξ + Matrix.of A) Q • vA k A with hGfun
  have hGmem : ∀ k, MemLp (Gfun k) 2 (haarO n) := by
    intro k
    have : Gfun k = ∑ A ∈ (Mk k).range, (fun Q : Od n => chi (Ξ + Matrix.of A) Q • vA k A) := by
      funext Q; simp [hGfun, Finset.sum_apply]
    rw [this]
    exact memLp_finset_sum' _ (fun A _ => memLp_chi_const _ _)
  set G : ℕ → Lp (Lp W 2 ν) 2 (haarO n) := fun k => (hGmem k).toLp _ with hG
  have hclosed : IsClosed ((VH n (r + 1) (Lp W 2 ν) : Submodule ℂ _) : Set (Lp (Lp W 2 ν) 2 (haarO n))) :=
    Submodule.isClosed_topologicalClosure _
  have hGin : ∀ k, G k ∈ VH n (r + 1) (Lp W 2 ν) := by
    intro k
    have hfun : Gfun k = ∑ A ∈ (Mk k).range, (fun Q : Od n => chi (Ξ + Matrix.of A) Q • vA k A) := by
      funext Q; simp [hGfun, Finset.sum_apply]
    have hGk : G k = ∑ A ∈ (Mk k).range, (memLp_chi_const (Ξ + Matrix.of A) (vA k A)).toLp _ := by
      rw [← toLp_sum' _ _ (fun A => memLp_chi_const (Ξ + Matrix.of A) (vA k A))]
      simp only [hG]
      congr 1
    rw [hGk]
    apply Submodule.sum_mem
    intro A hA
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨Ξ + Matrix.of A, vA k A, ?_, MemLp.coeFn_toLp _⟩
    have hAs : A ∈ s := by
      obtain ⟨y, rfl⟩ := (Mk k).mem_range.mp hA
      exact SimpleFunc.approxOn_mem hMvm h0 k y
    calc (Ξ + Matrix.of A).rank ≤ Ξ.rank + (Matrix.of A).rank := mrank_add_le _ _
      _ ≤ r + 1 := Nat.add_le_add hΞ hAs
  -- the inner sums are multiplication operators
  have hMkm : ∀ k, ∀ i j, Measurable fun y => (Matrix.of ((Mk k) y)) i j := fun k i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (Mk k).measurable)
  have hinner : ∀ k Q, ∑ A ∈ (Mk k).range, chi (Matrix.of A) Q • vA k A =
      Um (fun y => Matrix.of ((Mk k) y)) (hMkm k) Q ξ := by
    intro k Q
    apply Lp.ext
    have hsum : ∀ (t : Finset (Fin n → Fin n → ℝ)),
        ((∑ A ∈ t, chi (Matrix.of A) Q • vA k A : Lp W 2 ν) : Y → W) =ᵐ[ν]
          fun y => ∑ A ∈ t, chi (Matrix.of A) Q • (vA k A : Y → W) y := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero _ _ _
      | insert A t hA ih =>
        simp only [Finset.sum_insert hA]
        filter_upwards [Lp.coeFn_add (chi (Matrix.of A) Q • vA k A) (∑ B ∈ t, chi (Matrix.of B) Q • vA k B),
          Lp.coeFn_smul (chi (Matrix.of A) Q) (vA k A), ih] with y e1 e2 e3
        rw [e1, Pi.add_apply, e2, e3, Pi.smul_apply]
    have hind : ∀ᵐ y ∂ν, ∀ A ∈ (Mk k).range, (vA k A : Y → W) y = ((Mk k) ⁻¹' {A}).indicator (ξ : Y → W) y := by
      rw [Filter.eventually_all_finset]
      intro A _
      exact MemLp.coeFn_toLp _
    filter_upwards [hsum (Mk k).range, hind, Um_coeFn (fun y => Matrix.of ((Mk k) y)) (hMkm k) Q ξ]
      with y e1 e2 e3
    rw [e1, e3, Finset.sum_congr rfl (fun A hA => by rw [e2 A hA]), Finset.sum_eq_single ((Mk k) y)]
    · rw [Set.indicator_of_mem (by simp)]
    · intro A _ hA
      rw [Set.indicator_of_notMem (by simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact fun h => hA h.symm), smul_zero]
    · intro h; exact absurd ((Mk k).mem_range_self y) h
  have hGfun : ∀ k Q, Gfun k Q = chi Ξ Q • Um (fun y => Matrix.of ((Mk k) y)) (hMkm k) Q ξ := by
    intro k Q
    rw [← hinner, Finset.smul_sum]
    simp only [hGfun, smul_smul, chi_mul]
  -- pointwise convergence for each `Q`
  have hpt : ∀ Q, Filter.Tendsto (fun k => ‖Gfun k Q - chi Ξ Q • Um M hM Q ξ‖ₑ) Filter.atTop (nhds 0) := by
    intro Q
    have heq : ∀ k, ‖Gfun k Q - chi Ξ Q • Um M hM Q ξ‖ₑ =
        eLpNorm (fun y => (chi (Matrix.of ((Mk k) y)) Q - chi (M y) Q) • (ξ : Y → W) y) 2 ν := by
      intro k
      rw [hGfun, ← smul_sub, enorm_smul, ← ofReal_norm_eq_enorm (chi Ξ Q), norm_chi, ENNReal.ofReal_one,
        one_mul, Lp.enorm_def]
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub (Um (fun y => Matrix.of ((Mk k) y)) (hMkm k) Q ξ) (Um M hM Q ξ),
        Um_coeFn (fun y => Matrix.of ((Mk k) y)) (hMkm k) Q ξ, Um_coeFn M hM Q ξ] with y e1 e2 e3
      rw [e1, Pi.sub_apply, e2, e3, sub_smul]
    simp only [heq]
    apply tendsto_mul_sub (fun k y => chi (Matrix.of ((Mk k) y)) Q) (fun y => chi (M y) Q)
      (fun k => meas_y _ (hMkm k) Q) (meas_y M hM Q) (fun _ _ => norm_chi _ _) (fun _ => norm_chi _ _)
    filter_upwards with y
    have hmem : Mv y ∈ closure s := subset_closure (show Mv y ∈ s from hrk y)
    have ht := SimpleFunc.tendsto_approxOn hMvm h0 hmem
    have hc := ((continuous_chi_pi 0 Q).tendsto (Mv y)).comp ht
    simp only [zero_add, Function.comp_def] at hc
    exact hc
  -- convergence in `L²`
  have hlim : Filter.Tendsto G Filter.atTop (nhds F) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hcongr : ∀ k, eLpNorm ((G k : Od n → Lp W 2 ν) - (F : Od n → Lp W 2 ν)) 2 (haarO n) =
        eLpNorm (fun Q => Gfun k Q - chi Ξ Q • Um M hM Q ξ) 2 (haarO n) := by
      intro k
      apply eLpNorm_congr_ae
      filter_upwards [MemLp.coeFn_toLp (hGmem k), hF] with Q e1 e2
      simp only [Pi.sub_apply]
      rw [show (G k : Od n → Lp W 2 ν) Q = Gfun k Q from e1, e2]
    simp only [hcongr]
    have hlin : Filter.Tendsto (fun k => ∫⁻ Q, ‖Gfun k Q - chi Ξ Q • Um M hM Q ξ‖ₑ ^ (2 : ℝ) ∂haarO n)
        Filter.atTop (nhds 0) := by
      have h0' : (0 : ENNReal) = ∫⁻ _Q : Od n, (0 : ENNReal) ∂haarO n := by simp
      rw [h0']
      apply tendsto_lintegral_of_dominated_convergence' (fun _ => (2 * ‖ξ‖ₑ) ^ (2 : ℝ))
      · intro k
        apply AEMeasurable.pow_const
        apply AEStronglyMeasurable.enorm
        apply AEStronglyMeasurable.sub
        · exact (hGmem k).1
        · exact ((continuous_chi_Q Ξ).smul (Um_cont M hM ξ)).aestronglyMeasurable
      · intro k
        filter_upwards with Q
        apply ENNReal.rpow_le_rpow _ (by norm_num)
        rw [hGfun, ← smul_sub, enorm_smul, ← ofReal_norm_eq_enorm (chi Ξ Q), norm_chi, ENNReal.ofReal_one,
          one_mul]
        calc ‖Um (fun y => Matrix.of ((Mk k) y)) (hMkm k) Q ξ - Um M hM Q ξ‖ₑ ≤
            ‖Um (fun y => Matrix.of ((Mk k) y)) (hMkm k) Q ξ‖ₑ + ‖Um M hM Q ξ‖ₑ := enorm_sub_le
          _ = 2 * ‖ξ‖ₑ := by
            rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, LinearIsometry.norm_map,
              LinearIsometry.norm_map, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
              ← ofReal_norm_eq_enorm, ← two_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      · rw [lintegral_const]
        exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
          (ENNReal.mul_ne_top (by norm_num) enorm_ne_top)) (measure_ne_top _ _)
      · filter_upwards with Q
        have hp2 := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _ |>.comp (hpt Q)
        rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hp2
        exact hp2
    have := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp hlin
    simp only [Function.comp_def] at this
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
    refine this.congr (fun k => ?_)
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp
  exact hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hGin)

theorem PL_VH (M : Y → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable fun y => M y i j)
    (hrk : ∀ y, (M y).rank ≤ 1) (r : ℕ) (Ψ : Lp (Lp W 2 ν) 2 (haarO n)) (hΨ : Ψ ∈ VH n r (Lp W 2 ν)) :
    PL M hM Ψ ∈ VH n (r + 1) (Lp W 2 ν) := by
  have hcomap : VH n r (Lp W 2 ν) ≤ (VH n (r + 1) (Lp W 2 ν)).comap (PL M hM).toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · rw [Submodule.span_le]
      rintro f ⟨Ξ, ξ, hΞ, hfg⟩
      show PL M hM f ∈ VH n (r + 1) (Lp W 2 ν)
      apply gen_mem2 M hM hrk r Ξ hΞ ξ
      filter_upwards [PL_coeFn M hM f, hfg] with Q e1 e2
      rw [e1, e2, map_smul]
    · exact (Submodule.isClosed_topologicalClosure _).preimage (PL M hM).continuous
  exact hcomap hΨ

end POp

section Final

variable {n : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The rank-one symbol of the matrix phase oracle. -/
def Gam (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (y : Y) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec (ι y).2 (ι y).1

theorem Gam_meas (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (hι : Measurable ι) :
    ∀ i j, Measurable fun y => Gam ι y i j := by
  intro i j
  simp only [Gam, Matrix.vecMulVec_apply]
  exact ((measurable_pi_apply i).comp (measurable_snd.comp hι)).mul
    ((measurable_pi_apply j).comp (measurable_fst.comp hι))

theorem negGam_meas (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (hι : Measurable ι) :
    ∀ i j, Measurable fun y => (-Gam ι y) i j := by
  intro i j
  simp only [Matrix.neg_apply]
  exact (Gam_meas ι hι i j).neg

theorem Gam_rank (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (y : Y) : (Gam ι y).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le _ _

theorem negGam_rank (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (y : Y) : (-Gam ι y).rank ≤ 1 := by
  rw [mrank_neg]; exact Gam_rank ι y

theorem phase_eq_chi (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (y : Y) (Q : Od n) :
    Complex.exp ((((ι y).2 ⬝ᵥ (Matrix.mulVec (Q : Matrix (Fin n) (Fin n) ℝ) (ι y).1) : ℝ) : ℂ) * Complex.I) =
      chi (Gam ι y) Q := by
  unfold chi
  congr 1
  rw [mul_comm]
  congr 2
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Gam,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem phase_Um (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (hι : Measurable ι) (Q : Od n) (v : Lp W 2 ν) :
    Supplement.matPhaseOracle ν W ι hι (Q : Matrix (Fin n) (Fin n) ℝ) v = Um (Gam ι) (Gam_meas ι hι) Q v := by
  apply Lp.ext
  unfold Supplement.matPhaseOracle
  filter_upwards [Supplement.coeFn_phaseMul ν W _ _ v, Um_coeFn (Gam ι) (Gam_meas ι hι) Q v] with y e1 e2
  rw [e1, e2, phase_eq_chi]

theorem phase_symm_Um (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (hι : Measurable ι) (Q : Od n) (v : Lp W 2 ν) :
    (Supplement.matPhaseOracle ν W ι hι (Q : Matrix (Fin n) (Fin n) ℝ)).symm v =
      Um (fun y => -Gam ι y) (negGam_meas ι hι) Q v := by
  rw [LinearIsometryEquiv.symm_apply_eq, phase_Um]
  apply Lp.ext
  filter_upwards [Um_coeFn (Gam ι) (Gam_meas ι hι) Q (Um (fun y => -Gam ι y) (negGam_meas ι hι) Q v),
    Um_coeFn (fun y => -Gam ι y) (negGam_meas ι hι) Q v] with y e1 e2
  rw [e1, e2, smul_smul, chi_neg_mul, one_smul]

theorem cost_dir (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (hι : Measurable ι) {T : ℕ} (inv : Fin T → Bool)
    (j : Fin T) :
    HasFourierRankCost (fun Q : Od n => Supplement.dirOracles
      (Supplement.matPhaseOracle ν W ι hι (Q : Matrix (Fin n) (Fin n) ℝ)) inv j) 1 := by
  intro r Ψ hΨ
  have cP : ∃ Φ ∈ VH n (r + 1) (Lp W 2 ν), Φ =ᵐ[haarO n] fun Q =>
      Supplement.matPhaseOracle ν W ι hι (Q : Matrix (Fin n) (Fin n) ℝ) ((Ψ : Od n → Lp W 2 ν) Q) := by
    refine ⟨PL (Gam ι) (Gam_meas ι hι) Ψ, PL_VH _ _ (Gam_rank ι) r Ψ hΨ, ?_⟩
    filter_upwards [PL_coeFn (Gam ι) (Gam_meas ι hι) Ψ] with Q e
    rw [e, phase_Um]
  have cPs : ∃ Φ ∈ VH n (r + 1) (Lp W 2 ν), Φ =ᵐ[haarO n] fun Q =>
      (Supplement.matPhaseOracle ν W ι hι (Q : Matrix (Fin n) (Fin n) ℝ)).symm ((Ψ : Od n → Lp W 2 ν) Q) := by
    refine ⟨PL (fun y => -Gam ι y) (negGam_meas ι hι) Ψ, PL_VH _ _ (negGam_rank ι) r Ψ hΨ, ?_⟩
    filter_upwards [PL_coeFn (fun y => -Gam ι y) (negGam_meas ι hι) Ψ] with Q e
    rw [e, phase_symm_Um]
  unfold Supplement.dirOracles
  by_cases h : inv j
  · simp only [h, if_true, LinearIsometryEquiv.symm_symm]
    exact ⟨cPs, cP⟩
  · simp only [h, Bool.false_eq_true, if_false]
    exact ⟨cP, cPs⟩

theorem det_pm (Q : Od n) : (Q : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨ (Q : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h := Q.2
  rw [Matrix.mem_orthogonalGroup_iff'] at h
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one, Matrix.det_transpose] at h2
  exact mul_self_eq_one_iff.mp h2

end Final

theorem main35 {n : ℕ} {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (hι : Measurable ι) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] (A : QueryAlg (Lp W 2 ν) Bool)
    (inv : Fin A.T → Bool)
    (hsucc : 1 / 2 < ∫ Q : Od n, A.outcomeProb
        (Supplement.dirOracles (Supplement.matPhaseOracle ν W ι hι (Q : Matrix (Fin n) (Fin n) ℝ)) inv)
        {b | boolSign b = (Q : Matrix (Fin n) (Fin n) ℝ).det} ∂haarO n) :
    (n : ℝ) / 2 ≤ A.T := by
  by_contra hlt
  push_neg at hlt
  have h2T : 2 * A.T < n := by
    have : (2 * A.T : ℝ) < n := by linarith
    exact_mod_cast this
  have hn : 1 ≤ n := by omega
  obtain ⟨_, _, h3c⟩ := theorem_3_3 (n := n) A.toQueryCircuit
    (fun Q => Supplement.dirOracles (Supplement.matPhaseOracle ν W ι hι (Q : Matrix (Fin n) (Fin n) ℝ)) inv)
    (fun _ => 1) (fun j => cost_dir ι hι inv j)
  have hsum : (∑ _j : Fin A.T, (1 : ℕ)) = A.T := by simp
  have hFm : Measurable fun Q : Od n => (Q : Matrix (Fin n) (Fin n) ℝ).det := by
    have : Continuous fun Q : Od n => (Q : Matrix (Fin n) (Fin n) ℝ).det :=
      Continuous.matrix_det continuous_subtype_val
    exact this.measurable
  have horth : ∀ f ∈ Ar n (2 * ∑ _j : Fin A.T, (1 : ℕ)),
      ∫ Q, (((Q : Matrix (Fin n) (Fin n) ℝ).det : ℝ) : ℂ) * f Q ∂haarO n = 0 := by
    intro f hf
    rw [hsum] at hf
    have hmono : Ar n (2 * A.T) ≤ Ar n (n - 1) := by
      apply Submodule.topologicalClosure_mono
      apply Submodule.span_mono
      rintro g ⟨Ξ, hΞ, hg⟩
      exact ⟨Ξ, hΞ.trans (by omega), hg⟩
    exact (lemma_3_4 hn).2.2 f (hmono hf)
  have := h3c (fun Q => (Q : Matrix (Fin n) (Fin n) ℝ).det) hFm det_pm horth A.meas
  have heq : ∫ Q : Od n, A.outcomeProb
        (Supplement.dirOracles (Supplement.matPhaseOracle ν W ι hι (Q : Matrix (Fin n) (Fin n) ℝ)) inv)
        {b | boolSign b = (Q : Matrix (Fin n) (Fin n) ℝ).det} ∂haarO n = 1 / 2 := this
  linarith

end FourierRankQLB.Aux35

open FourierRankQLB
open Supplement

theorem solution {n : ℕ} {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (hι : Measurable ι) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] (A : QueryAlg (Lp W 2 ν) Bool)
    (inv : Fin A.T → Bool)
    (hsucc : 1 / 2 < ∫ Q : Od n, A.outcomeProb
        (dirOracles (matPhaseOracle ν W ι hι (Q : Matrix (Fin n) (Fin n) ℝ)) inv)
        {b | boolSign b = (Q : Matrix (Fin n) (Fin n) ℝ).det} ∂haarO n) :
    (n : ℝ) / 2 ≤ A.T :=
  FourierRankQLB.Aux35.main35 ν ι hι A inv hsucc
