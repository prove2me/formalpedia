-- Prove2me | solution 1 for FourierRankQLB.Supplement.theorem_3_9
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:42:27.20282+00:00
-- url     : https://prove2.me/submissions/c811857e-cea2-47e5-8f8e-f3c2400056a3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_cc.hex_85.Def_FourierRankQLB_Supplement_matPhaseOracle
import Definitions.hex_a2.hex_15.Def_FourierRankQLB_Supplement_dirOracles
import Definitions.hex_f3.hex_53.Def_FourierRankQLB_QueryAlg_outcomeProb
import Definitions.hex_fe.hex_ff.Def_FourierRankQLB_boolSign
import Definitions.hex_04.hex_4c.Def_FourierRankQLB_haarO
import Theorems.hex_13.hex_8d.Thm_FourierRankQLB_theorem_3_3
import Theorems.hex_6e.hex_06.Thm_FourierRankQLB_lemma_3_4
import Theorems.hex_c5.hex_2d.Thm_FourierRankQLB_lemma_3_7
import Definitions.hex_d4.hex_ea.Def_FourierRankQLB_Supplement_symPart
import Definitions.hex_24.hex_04.Def_BlockBochner_lamMin
import Definitions.hex_94.hex_2d.Def_FourierRankQLB_gd
import Definitions.hex_b9.hex_fb.Def_FourierRankQLB_alpha
import Definitions.hex_e0.hex_d4.Def_FourierRankQLB_muPlus
import Definitions.hex_2b.hex_94.Def_FourierRankQLB_muMinus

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

namespace FourierRankQLB.Aux39

open FourierRankQLB FourierRankQLB.Aux35

section Cost

variable {n : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- the two rank-one halves of the symbol of the `S_Q` phase -/
noncomputable def G1 (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (y : Y) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec ((1 / 2 : ℝ) • (ι y).2) (ι y).1

noncomputable def G2 (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (y : Y) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec ((1 / 2 : ℝ) • (ι y).1) (ι y).2

theorem G1_meas (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (hι : Measurable ι) :
    ∀ i j, Measurable fun y => G1 ι y i j := by
  intro i j
  simp only [G1, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  exact (measurable_const.mul ((measurable_pi_apply i).comp (measurable_snd.comp hι))).mul
    ((measurable_pi_apply j).comp (measurable_fst.comp hι))

theorem G2_meas (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (hι : Measurable ι) :
    ∀ i j, Measurable fun y => G2 ι y i j := by
  intro i j
  simp only [G2, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  exact (measurable_const.mul ((measurable_pi_apply i).comp (measurable_fst.comp hι))).mul
    ((measurable_pi_apply j).comp (measurable_snd.comp hι))

theorem nG1_meas (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (hι : Measurable ι) :
    ∀ i j, Measurable fun y => (-G1 ι y) i j := fun i j => by
  simp only [Matrix.neg_apply]; exact (G1_meas ι hι i j).neg

theorem nG2_meas (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (hι : Measurable ι) :
    ∀ i j, Measurable fun y => (-G2 ι y) i j := fun i j => by
  simp only [Matrix.neg_apply]; exact (G2_meas ι hι i j).neg

theorem G1_rank (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (y : Y) : (G1 ι y).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le _ _

theorem G2_rank (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (y : Y) : (G2 ι y).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le _ _

theorem nG1_rank (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (y : Y) : (-G1 ι y).rank ≤ 1 := by
  rw [mrank_neg]; exact G1_rank ι y

theorem nG2_rank (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (y : Y) : (-G2 ι y).rank ≤ 1 := by
  rw [mrank_neg]; exact G2_rank ι y

theorem vmv_chi (u v : Fin n → ℝ) (Q : Od n) :
    Complex.exp (((u ⬝ᵥ (Matrix.mulVec (Q : Matrix (Fin n) (Fin n) ℝ) v) : ℝ) : ℂ) * Complex.I) =
      chi (Matrix.vecMulVec u v) Q := by
  unfold chi
  congr 1
  rw [mul_comm]
  congr 2
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem sym_phase (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (y : Y) (Q : Od n) :
    Complex.exp ((((ι y).2 ⬝ᵥ (Matrix.mulVec (Supplement.symPart Q) (ι y).1) : ℝ) : ℂ) *
      Complex.I) = chi (G1 ι y) Q * chi (G2 ι y) Q := by
  have ht : (ι y).2 ⬝ᵥ (Matrix.mulVec (Matrix.transpose (Q : Matrix (Fin n) (Fin n) ℝ)) (ι y).1) =
      (ι y).1 ⬝ᵥ (Matrix.mulVec (Q : Matrix (Fin n) (Fin n) ℝ) (ι y).2) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hreal : (ι y).2 ⬝ᵥ (Matrix.mulVec (Supplement.symPart Q) (ι y).1) =
      ((1 / 2 : ℝ) • (ι y).2) ⬝ᵥ (Matrix.mulVec (Q : Matrix (Fin n) (Fin n) ℝ) (ι y).1) +
      ((1 / 2 : ℝ) • (ι y).1) ⬝ᵥ (Matrix.mulVec (Q : Matrix (Fin n) (Fin n) ℝ) (ι y).2) := by
    simp only [Supplement.symPart, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
      smul_dotProduct, dotProduct_add, smul_eq_mul]
    rw [ht]
    ring
  rw [G1, G2, ← vmv_chi, ← vmv_chi, ← Complex.exp_add, ← add_mul, hreal]
  push_cast
  rfl

theorem symPhase_Um (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (hι : Measurable ι) (Q : Od n)
    (v : Lp W 2 ν) :
    Supplement.matPhaseOracle ν W ι hι (Supplement.symPart Q) v =
      Um (G1 ι) (G1_meas ι hι) Q (Um (G2 ι) (G2_meas ι hι) Q v) := by
  apply Lp.ext
  unfold Supplement.matPhaseOracle
  filter_upwards [Supplement.coeFn_phaseMul ν W _ _ v,
    Um_coeFn (G1 ι) (G1_meas ι hι) Q (Um (G2 ι) (G2_meas ι hι) Q v),
    Um_coeFn (G2 ι) (G2_meas ι hι) Q v] with y e1 e2 e3
  rw [e1, e2, e3, sym_phase, smul_smul]

theorem symPhase_symm_Um (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (hι : Measurable ι) (Q : Od n)
    (v : Lp W 2 ν) :
    (Supplement.matPhaseOracle ν W ι hι (Supplement.symPart Q)).symm v =
      Um (fun y => -G1 ι y) (nG1_meas ι hι) Q (Um (fun y => -G2 ι y) (nG2_meas ι hι) Q v) := by
  rw [LinearIsometryEquiv.symm_apply_eq, symPhase_Um]
  apply Lp.ext
  filter_upwards [Um_coeFn (G1 ι) (G1_meas ι hι) Q (Um (G2 ι) (G2_meas ι hι) Q
      (Um (fun y => -G1 ι y) (nG1_meas ι hι) Q (Um (fun y => -G2 ι y) (nG2_meas ι hι) Q v))),
    Um_coeFn (G2 ι) (G2_meas ι hι) Q
      (Um (fun y => -G1 ι y) (nG1_meas ι hι) Q (Um (fun y => -G2 ι y) (nG2_meas ι hι) Q v)),
    Um_coeFn (fun y => -G1 ι y) (nG1_meas ι hι) Q (Um (fun y => -G2 ι y) (nG2_meas ι hι) Q v),
    Um_coeFn (fun y => -G2 ι y) (nG2_meas ι hι) Q v] with y e1 e2 e3 e4
  rw [e1, e2, e3, e4, smul_smul, smul_smul, smul_smul]
  have h1 := chi_neg_mul (G1 ι y) Q
  have h2 := chi_neg_mul (G2 ι y) Q
  have : chi (G1 ι y) Q * chi (G2 ι y) Q * chi (-G1 ι y) Q * chi (-G2 ι y) Q = 1 := by
    calc _ = (chi (G1 ι y) Q * chi (-G1 ι y) Q) * (chi (G2 ι y) Q * chi (-G2 ι y) Q) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  rw [this, one_smul]

theorem cost_sym (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (hι : Measurable ι) {T : ℕ}
    (inv : Fin T → Bool) (j : Fin T) :
    HasFourierRankCost (fun Q : Od n => Supplement.dirOracles
      (Supplement.matPhaseOracle ν W ι hι (Supplement.symPart Q)) inv j) 2 := by
  intro r Ψ hΨ
  have cP : ∃ Φ ∈ VH n (r + 2) (Lp W 2 ν), Φ =ᵐ[haarO n] fun Q =>
      Supplement.matPhaseOracle ν W ι hι (Supplement.symPart Q) ((Ψ : Od n → Lp W 2 ν) Q) := by
    refine ⟨PL (G1 ι) (G1_meas ι hι) (PL (G2 ι) (G2_meas ι hι) Ψ),
      PL_VH _ _ (G1_rank ι) (r + 1) _ (PL_VH _ _ (G2_rank ι) r Ψ hΨ), ?_⟩
    filter_upwards [PL_coeFn (G1 ι) (G1_meas ι hι) (PL (G2 ι) (G2_meas ι hι) Ψ),
      PL_coeFn (G2 ι) (G2_meas ι hι) Ψ] with Q e1 e2
    rw [e1, e2, symPhase_Um]
  have cPs : ∃ Φ ∈ VH n (r + 2) (Lp W 2 ν), Φ =ᵐ[haarO n] fun Q =>
      (Supplement.matPhaseOracle ν W ι hι (Supplement.symPart Q)).symm
        ((Ψ : Od n → Lp W 2 ν) Q) := by
    refine ⟨PL (fun y => -G1 ι y) (nG1_meas ι hι) (PL (fun y => -G2 ι y) (nG2_meas ι hι) Ψ),
      PL_VH _ _ (nG1_rank ι) (r + 1) _ (PL_VH _ _ (nG2_rank ι) r Ψ hΨ), ?_⟩
    filter_upwards [PL_coeFn (fun y => -G1 ι y) (nG1_meas ι hι)
        (PL (fun y => -G2 ι y) (nG2_meas ι hι) Ψ),
      PL_coeFn (fun y => -G2 ι y) (nG2_meas ι hι) Ψ] with Q e1 e2
    rw [e1, e2, symPhase_symm_Um]
  unfold Supplement.dirOracles
  by_cases h : inv j
  · simp only [h, if_true, LinearIsometryEquiv.symm_symm]
    exact ⟨cPs, cP⟩
  · simp only [h, Bool.false_eq_true, if_false]
    exact ⟨cP, cPs⟩

end Cost


section Push

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pushforward of a POVM along a measurable map (classical post-processing). -/
noncomputable def povmPush {X X' : Type} [MeasurableSpace X] [MeasurableSpace X']
    (M : POVM X H) (f : X → X') (hf : Measurable f) : POVM X' H where
  eff S := M.eff (f ⁻¹' S)
  isPositive_eff S hS := M.isPositive_eff _ (hf hS)
  eff_univ := by rw [Set.preimage_univ, M.eff_univ]
  hasSum_eff x g hg hdisj := by
    have := M.hasSum_eff x (fun i => f ⁻¹' g i) (fun i => hf (hg i))
      (fun i j hij => (hdisj hij).preimage f)
    rwa [← Set.preimage_iUnion] at this

lemma povmPush_prob {X X' : Type} [MeasurableSpace X] [MeasurableSpace X']
    (M : POVM X H) (f : X → X') (hf : Measurable f) (ψ : H) (S : Set X') :
    (povmPush M f hf).prob ψ S = M.prob ψ (f ⁻¹' S) := rfl

lemma povm_inner_empty {X : Type} [MeasurableSpace X] (M : POVM X H) (x : H) :
    inner ℂ x (M.eff ∅ x) = 0 := by
  have h := M.hasSum_eff x (fun _ => ∅) (fun _ => MeasurableSet.empty)
    (fun i j _ => disjoint_bot_left)
  rw [Set.iUnion_empty] at h
  have hs := h.summable
  have ht := hs.tendsto_atTop_zero
  exact tendsto_nhds_unique tendsto_const_nhds ht

lemma povm_prob_mono {X : Type} [MeasurableSpace X] (M : POVM X H) (ψ : H) {S S' : Set X}
    (hS : MeasurableSet S) (hS' : MeasurableSet S') (hsub : S ⊆ S') :
    M.prob ψ S ≤ M.prob ψ S' := by
  classical
  set g : ℕ → Set X := fun i => if i = 0 then S else if i = 1 then S' \ S else ∅ with hg
  have hgm : ∀ i, MeasurableSet (g i) := by
    intro i; simp only [hg]; split_ifs
    · exact hS
    · exact hS'.diff hS
    · exact MeasurableSet.empty
  have hgd : Pairwise (Function.onFun Disjoint g) := by
    intro i j hij
    simp only [Function.onFun, hg]
    split_ifs with h1 h2 h3 h4 h5 h6 <;> first
      | (exfalso; omega)
      | exact Set.disjoint_sdiff_right
      | exact Set.disjoint_sdiff_left
      | exact disjoint_bot_left
      | exact disjoint_bot_right
  have hU : (⋃ i, g i) = S' := by
    ext x
    simp only [Set.mem_iUnion, hg]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with h1 h2
      · exact hsub hi
      · exact hi.1
      · exact absurd hi (Set.notMem_empty x)
    · intro hx
      by_cases hxS : x ∈ S
      · exact ⟨0, by simp [hxS]⟩
      · exact ⟨1, by simp [hx, hxS]⟩
  have h := M.hasSum_eff ψ g hgm hgd
  rw [hU] at h
  have hfin : ∀ i ∉ Finset.range 2, inner ℂ ψ (M.eff (g i) ψ) = 0 := by
    intro i hi
    have : i ≠ 0 ∧ i ≠ 1 := by simp at hi; omega
    simp only [hg, if_neg this.1, if_neg this.2]
    exact povm_inner_empty M ψ
  have h2 : HasSum (fun i => inner ℂ ψ (M.eff (g i) ψ))
      (∑ i ∈ Finset.range 2, inner ℂ ψ (M.eff (g i) ψ)) := hasSum_sum_of_ne_finset_zero hfin
  have heq := h.unique h2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at heq
  simp only [hg, if_pos rfl, if_neg one_ne_zero, if_true, ↓reduceIte] at heq
  unfold POVM.prob
  rw [heq, Complex.add_re]
  have := (M.isPositive_eff _ (hS'.diff hS)).re_inner_nonneg_right ψ
  simp only [RCLike.re_to_complex] at this
  linarith

end Push

section Meas

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma stateAt_norm (C : QueryCircuit H) (O : Fin C.T → (H ≃ₗᵢ[ℂ] H)) :
    ∀ (k : ℕ) (hk : k < C.T + 1), ‖C.stateAt O k hk‖ = 1 := by
  intro k
  induction k with
  | zero => intro hk; simp only [QueryCircuit.stateAt, LinearIsometryEquiv.norm_map, C.norm_ψ₀]
  | succ k ih =>
    intro hk
    simp only [QueryCircuit.stateAt, LinearIsometryEquiv.norm_map]
    exact ih _

lemma finalState_norm (C : QueryCircuit H) (O : Fin C.T → (H ≃ₗᵢ[ℂ] H)) :
    ‖C.finalState O‖ = 1 := stateAt_norm C O _ _

lemma prob_abs_le {X : Type} [MeasurableSpace X] (M : POVM X H) (ψ : H) (S : Set X) :
    |M.prob ψ S| ≤ ‖M.eff S‖ * ‖ψ‖ * ‖ψ‖ := by
  unfold POVM.prob
  calc |(inner ℂ ψ (M.eff S ψ)).re| ≤ ‖inner ℂ ψ (M.eff S ψ)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖ψ‖ * ‖M.eff S ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (‖M.eff S‖ * ‖ψ‖) := by gcongr; exact (M.eff S).le_opNorm ψ
    _ = ‖M.eff S‖ * ‖ψ‖ * ‖ψ‖ := by ring

end Meas

end FourierRankQLB.Aux39

namespace FourierRankQLB.Aux39E

open Matrix Polynomial FourierRankQLB
open scoped ComplexOrder

lemma dot_self_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem root_norm_eq_one {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) (z : ℂ)
    (hz : z ∈ (charpoly (Q.map (algebraMap ℝ ℂ))).roots) : ‖z‖ = 1 := by
  set Qc := Q.map (algebraMap ℝ ℂ) with hQc
  have hroot : (charpoly Qc).eval z = 0 := (mem_roots (charpoly_monic Qc).ne_zero).1 hz
  rw [eval_charpoly] at hroot
  obtain ⟨v, hv, hzv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hroot
  have hQv : Qc *ᵥ v = z • v := by
    have h := hzv
    rw [Matrix.sub_mulVec, sub_eq_zero] at h
    rw [← h]
    ext i
    simp [scalar_apply, Matrix.mulVec_diagonal]
  have hunit : Qcᴴ * Qc = 1 := by
    have : Qcᴴ * Qc = (Qᵀ * Q).map (algebraMap ℝ ℂ) := by
      ext i j
      simp only [hQc, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
        Matrix.transpose_apply, map_sum, map_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Complex.conj_ofReal]
    rw [this, hQ, Matrix.map_one _ (map_zero _) (map_one _)]
  have hnorm : star (Qc *ᵥ v) ⬝ᵥ (Qc *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hunit, Matrix.vecMul_one]
  rw [hQv, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul] at hnorm
  have hne : star v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_star_self_eq_zero.1 h)
  have h1 : star z * z = 1 := by
    have := hnorm
    rw [← sub_eq_zero, ← sub_one_mul] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)
  have h2 : (Complex.normSq z : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self]; exact h1
  have h3 : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]; exact_mod_cast h2
  have h4 := norm_nonneg z
  nlinarith



lemma orth_tq {d : ℕ} (Q : Od d) :
    (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ * (Q : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff' (n := Fin d) (R := ℝ)).mp Q.2
  exact h

lemma eig_norm {d : ℕ} (Q : Od d) (z : ℂ) (hz : z ∈ eigenvaluesC Q) : ‖z‖ = 1 :=
  root_norm_eq_one _ (orth_tq Q) z hz

lemma roots_conj {d : ℕ} (Q : Od d) :
    (eigenvaluesC Q).map (starRingEnd ℂ) = eigenvaluesC Q := by
  unfold eigenvaluesC
  set p := ((Q : Matrix (Fin d) (Fin d) ℝ).map (algebraMap ℝ ℂ)).charpoly with hp
  have hpc : p.map (starRingEnd ℂ) = p := by
    have hm : ((Q : Matrix (Fin d) (Fin d) ℝ).map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) =
        (Q : Matrix (Fin d) (Fin d) ℝ).map (algebraMap ℝ ℂ) := by
      ext i j
      simp [Matrix.map_apply, Complex.conj_ofReal]
    rw [hp, ← charpoly_map, hm]
  have h := roots_map_of_injective_of_card_eq_natDegree (p := p) (f := starRingEnd ℂ)
    (RingHom.injective _) IsAlgClosed.card_roots_eq_natDegree
  rw [hpc] at h
  exact h

lemma filter_neg_eq {d : ℕ} (Q : Od d) :
    (eigenvaluesC Q).filter (fun z => z.im < 0) =
      ((eigenvaluesC Q).filter (fun z => 0 < z.im)).map (starRingEnd ℂ) := by
  conv_lhs => rw [← roots_conj Q]
  rw [Multiset.filter_map]
  congr 1
  apply Multiset.filter_congr
  intro z _
  simp [Complex.conj_im]

lemma angleCount_full {d : ℕ} (Q : Od d) :
    angleCount Q (Set.Icc 0 Real.pi) =
      Multiset.card ((eigenvaluesC Q).filter (fun z => 0 < z.im)) := by
  have hall : ∀ θ ∈ eigenangles Q, θ ∈ Set.Icc 0 Real.pi := by
    intro θ hθ
    unfold eigenangles at hθ
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hθ
    have hz' := (Multiset.mem_filter.1 hz).2
    exact ⟨(Complex.arg_nonneg_iff.2 hz'.le), Complex.arg_le_pi z⟩
  unfold angleCount
  rw [(@Multiset.filter_eq_self ℝ (fun θ => θ ∈ Set.Icc 0 Real.pi)
    (fun θ => Classical.propDecidable _) (eigenangles Q)).mpr hall]
  unfold eigenangles
  rw [Multiset.card_map]

lemma card_eig {d : ℕ} (Q : Od d) : Multiset.card (eigenvaluesC Q) = d := by
  unfold eigenvaluesC
  rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]

lemma no_real_roots {d : ℕ} (Q : Od d) (h : angleCount Q (Set.Icc 0 Real.pi) * 2 = d) :
    ∀ z ∈ eigenvaluesC Q, z.im ≠ 0 := by
  rw [angleCount_full] at h
  set R := eigenvaluesC Q with hR
  have h1 := Multiset.filter_add_not (fun z : ℂ => 0 < z.im) R
  have h2 := Multiset.filter_add_not (fun z : ℂ => z.im < 0) (R.filter fun z => ¬ 0 < z.im)
  have h3 : (R.filter fun z => ¬ 0 < z.im).filter (fun z => z.im < 0) = R.filter (fun z => z.im < 0) := by
    rw [Multiset.filter_filter]
    apply Multiset.filter_congr
    intro z _
    constructor
    · intro hz; exact hz.1
    · intro hz; exact ⟨hz, by linarith⟩
  have h4 : Multiset.card (R.filter (fun z => z.im < 0)) = Multiset.card (R.filter (fun z => 0 < z.im)) := by
    rw [hR, filter_neg_eq, Multiset.card_map]
  have hcard := card_eig Q
  rw [← hR] at hcard
  have h5 : Multiset.card ((R.filter fun z => ¬ 0 < z.im).filter fun z => ¬ z.im < 0) = 0 := by
    have e1 := congrArg Multiset.card h1
    have e2 := congrArg Multiset.card h2
    rw [Multiset.card_add] at e1 e2
    rw [h3] at e2
    omega
  intro z hz hz0
  have : z ∈ (R.filter fun z => ¬ 0 < z.im).filter fun z => ¬ z.im < 0 := by
    simp only [Multiset.mem_filter]
    exact ⟨⟨hz, by linarith⟩, by linarith⟩
  rw [Multiset.card_eq_zero] at h5
  rw [h5] at this
  exact absurd this (Multiset.notMem_zero _)

lemma neg_one_eigvec {d : ℕ} (Q : Od d) (hdet : (Q : Matrix (Fin d) (Fin d) ℝ).det = -1) :
    ∃ u : Fin d → ℝ, (Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ u = -u ∧ ∑ i, u i ^ 2 = 1 := by
  have hQQ : (Q : Matrix (Fin d) (Fin d) ℝ) * (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 := by
    have h := (Matrix.mem_orthogonalGroup_iff (n := Fin d) (R := ℝ)).mp Q.2
    simpa [Matrix.star_eq_conjTranspose] using h
  have hdet0 : ((Q : Matrix (Fin d) (Fin d) ℝ) + 1).det = 0 := by
    have e : (Q : Matrix (Fin d) (Fin d) ℝ) + 1 =
        (Q : Matrix (Fin d) (Fin d) ℝ) * (1 + (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ) := by
      rw [Matrix.mul_add, Matrix.mul_one, hQQ]
    have e2 : (1 + (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ) = ((Q : Matrix (Fin d) (Fin d) ℝ) + 1)ᵀ := by
      rw [Matrix.transpose_add, Matrix.transpose_one, add_comm]
    have : ((Q : Matrix (Fin d) (Fin d) ℝ) + 1).det =
        -((Q : Matrix (Fin d) (Fin d) ℝ) + 1).det := by
      conv_lhs => rw [e]
      rw [Matrix.det_mul, hdet, e2, Matrix.det_transpose]; ring
    linarith
  obtain ⟨x, hx, hQx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  have hQx' : (Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x = -x := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at hQx
    exact eq_neg_of_add_eq_zero_left hQx
  have hxx : 0 < x ⬝ᵥ x := by
    rcases (dot_self_nonneg x).lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.1 h.symm) hx
  refine ⟨(1 / √(x ⬝ᵥ x)) • x, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, hQx', smul_neg]
  · have : ∑ i, ((1 / √(x ⬝ᵥ x)) • x) i ^ 2 = (1 / √(x ⬝ᵥ x)) ^ 2 * (x ⬝ᵥ x) := by
      simp only [Pi.smul_apply, smul_eq_mul, dotProduct, mul_pow, Finset.mul_sum, sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this, div_pow, one_pow, Real.sq_sqrt hxx.le, one_div, inv_mul_cancel₀ hxx.ne']


/-! ### Spectrum of the symmetric part -/

lemma orth_qqt {d : ℕ} (Q : Od d) :
    (Q : Matrix (Fin d) (Fin d) ℝ) * (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff (n := Fin d) (R := ℝ)).mp Q.2
  simpa [Matrix.star_eq_conjTranspose] using h

lemma orth_dot' {d : ℕ} (Q : Od d) (x : Fin d → ℝ) :
    ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) = x ⬝ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, orth_tq Q,
    Matrix.vecMul_one]

lemma mem_spectrum_eigvec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ)
    (h : μ ∈ spectrum ℝ A) : ∃ x : Fin d → ℝ, x ≠ 0 ∧ A *ᵥ x = μ • x := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at h
  obtain ⟨x, hx, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨x, hx, ?_⟩
  rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero] at hAx
  exact hAx.symm

lemma eigvec_mem_spectrum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) (x : Fin d → ℝ)
    (hx : x ≠ 0) (hAx : A *ᵥ x = μ • x) : μ ∈ spectrum ℝ A := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  apply Matrix.exists_mulVec_eq_zero_iff.1
  refine ⟨x, hx, ?_⟩
  rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
    hAx, sub_self]

lemma sym_quad {d : ℕ} (Q : Od d) (x : Fin d → ℝ) :
    x ⬝ᵥ (Supplement.symPart Q *ᵥ x) = x ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) := by
  have ht : x ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ x) = x ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  simp only [Supplement.symPart, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, smul_eq_mul, ht]
  ring

lemma quad_Q_ge {d : ℕ} (Q : Od d) (x : Fin d → ℝ) :
    -(x ⬝ᵥ x) ≤ x ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) := by
  have h1 := orth_dot' Q x
  have h2 : 0 ≤ (x + (Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) ⬝ᵥ (x + (Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) :=
    dot_self_nonneg _
  rw [add_dotProduct, dotProduct_add, dotProduct_add, h1, dotProduct_comm ((Q : Matrix _ _ ℝ) *ᵥ x) x] at h2
  linarith

lemma spectrum_ge {d : ℕ} (Q : Od d) (μ : ℝ) (h : μ ∈ spectrum ℝ (Supplement.symPart Q)) :
    -1 ≤ μ := by
  obtain ⟨x, hx, hSx⟩ := mem_spectrum_eigvec _ μ h
  have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne (dot_self_nonneg x)
    (fun h0 => hx (dotProduct_self_eq_zero.1 h0.symm))
  have h1 := sym_quad Q x
  rw [hSx, dotProduct_smul, smul_eq_mul] at h1
  have h2 := quad_Q_ge Q x
  nlinarith

lemma lamMin_det_neg {d : ℕ} (Q : Od d) (hdet : (Q : Matrix (Fin d) (Fin d) ℝ).det = -1) :
    BlockBochner.lamMin (Supplement.symPart Q) = -1 := by
  obtain ⟨u, hQu, hu⟩ := neg_one_eigvec Q hdet
  have hu0 : u ≠ 0 := by
    intro h; rw [h] at hu; simp at hu
  have hQtu : (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ u = -u := by
    have h1 : (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, orth_tq Q, Matrix.one_mulVec]
    rw [hQu, Matrix.mulVec_neg] at h1
    have h2 := congrArg Neg.neg h1
    rw [neg_neg] at h2
    exact h2
  have hSu : Supplement.symPart Q *ᵥ u = (-1 : ℝ) • u := by
    simp only [Supplement.symPart, Matrix.smul_mulVec, Matrix.add_mulVec, hQu, hQtu]
    ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]; ring
  have hmem := eigvec_mem_spectrum _ (-1) u hu0 hSu
  apply IsLeast.csInf_eq
  exact ⟨hmem, fun μ hμ => spectrum_ge Q μ hμ⟩


/-! ### From eigenvectors of `S_Q` to eigenvalues of `Q` -/

lemma root_of_eigvec {d : ℕ} (Q : Od d) (v : Fin d → ℂ) (hv : v ≠ 0) (lam : ℂ)
    (h : ((Q : Matrix (Fin d) (Fin d) ℝ).map (algebraMap ℝ ℂ)) *ᵥ v = lam • v) :
    lam ∈ eigenvaluesC Q := by
  unfold eigenvaluesC
  set Qc := (Q : Matrix (Fin d) (Fin d) ℝ).map (algebraMap ℝ ℂ) with hQc
  rw [mem_roots (charpoly_monic Qc).ne_zero, IsRoot.def, eval_charpoly]
  apply Matrix.exists_mulVec_eq_zero_iff.1
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, h]
  have : (scalar (Fin d) lam) *ᵥ v = lam • v := by
    ext i; simp [scalar_apply, Matrix.mulVec_diagonal]
  rw [this, sub_self]

lemma cplx_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    (A.map (algebraMap ℝ ℂ)) *ᵥ (fun i => (v i : ℂ)) = fun i => (((A *ᵥ v) i : ℝ) : ℂ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  push_cast
  rfl

lemma cplx_ne_zero {d : ℕ} (x : Fin d → ℝ) (hx : x ≠ 0) : (fun i => (x i : ℂ)) ≠ 0 := by
  intro h
  apply hx
  ext i
  have := congrFun h i
  simpa using this

lemma eig_neg_one_of_sym {d : ℕ} (Q : Od d)
    (h : (-1 : ℝ) ∈ spectrum ℝ (Supplement.symPart Q)) : (-1 : ℂ) ∈ eigenvaluesC Q := by
  obtain ⟨x, hx, hSx⟩ := mem_spectrum_eigvec _ (-1) h
  have h1 := sym_quad Q x
  rw [hSx, dotProduct_smul, smul_eq_mul] at h1
  have h2 := orth_dot' Q x
  set Qm := (Q : Matrix (Fin d) (Fin d) ℝ) with hQm
  have h3 : (Qm *ᵥ x + x) ⬝ᵥ (Qm *ᵥ x + x) = 0 := by
    have hc : (Qm *ᵥ x) ⬝ᵥ x = x ⬝ᵥ (Qm *ᵥ x) := dotProduct_comm _ _
    rw [add_dotProduct, dotProduct_add, dotProduct_add, h2, hc]
    linarith
  have hQx : Qm *ᵥ x = -x := eq_neg_of_add_eq_zero_left (dotProduct_self_eq_zero.1 h3)
  apply root_of_eigvec Q _ (cplx_ne_zero x hx)
  rw [cplx_mulVec, hQx]
  ext i
  simp

lemma eig_of_sym {d : ℕ} (Q : Od d) (μ : ℝ) (hμ : μ ∈ spectrum ℝ (Supplement.symPart Q))
    (h1 : -1 < μ) (h2 : μ < 1) :
    (⟨μ, √(1 - μ ^ 2)⟩ : ℂ) ∈ eigenvaluesC Q := by
  obtain ⟨x, hx, hSx⟩ := mem_spectrum_eigvec _ μ hμ
  set Qm := (Q : Matrix (Fin d) (Fin d) ℝ) with hQm
  have hsum : Qm *ᵥ x + Qmᵀ *ᵥ x = (2 * μ) • x := by
    have := hSx
    simp only [Supplement.symPart, Matrix.smul_mulVec, Matrix.add_mulVec] at this
    have h2 := congrArg (fun v => (2 : ℝ) • v) this
    simp only [smul_smul] at h2
    norm_num at h2
    rw [h2]
  have hQQ : Qm *ᵥ (Qm *ᵥ x) = (2 * μ) • (Qm *ᵥ x) - x := by
    have hqqt : Qm * Qmᵀ = 1 := orth_qqt Q
    have e : Qm *ᵥ (Qmᵀ *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hqqt, Matrix.one_mulVec]
    have h3 : Qm *ᵥ (Qm *ᵥ x + Qmᵀ *ᵥ x) = Qm *ᵥ ((2 * μ) • x) := by rw [hsum]
    rw [Matrix.mulVec_add, e, Matrix.mulVec_smul] at h3
    rw [← h3]
    abel
  set ν := √(1 - μ ^ 2) with hν
  have hν2 : ν ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hνpos : 0 < ν := Real.sqrt_pos.2 (by nlinarith)
  set lam : ℂ := ⟨μ, ν⟩ with hlam
  set Qc := Qm.map (algebraMap ℝ ℂ) with hQc
  set xc : Fin d → ℂ := fun i => (x i : ℂ) with hxc
  set Qx : Fin d → ℂ := fun i => ((Qm *ᵥ x) i : ℂ) with hQx
  have hQcx : Qc *ᵥ xc = Qx := cplx_mulVec Qm x
  have hQcQx : Qc *ᵥ Qx = (2 * μ : ℂ) • Qx - xc := by
    rw [hQx, cplx_mulVec, hQQ]
    ext i
    simp [hxc]
  set w : Fin d → ℂ := Qx - (starRingEnd ℂ lam) • xc with hw
  have hconj : (2 * μ : ℂ) - starRingEnd ℂ lam = lam := by
    apply Complex.ext <;> simp [hlam] <;> ring
  have hnorm : lam * starRingEnd ℂ lam = 1 := by
    rw [Complex.mul_conj, Complex.normSq_mk]
    have : μ * μ + ν * ν = 1 := by nlinarith
    rw [this]; simp
  have hQw : Qc *ᵥ w = lam • w := by
    rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, hQcQx, hQcx]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (Qx i) * hconj + (xc i) * hnorm
  have hw0 : w ≠ 0 := by
    intro h0
    apply hx
    ext i
    have := congrFun h0 i
    simp only [hw, hQx, hxc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    have him := congrArg Complex.im this
    simp [hlam] at him
    rcases him with h | h
    · exact absurd h hνpos.ne'
    · simpa using h
  exact root_of_eigvec Q w hw0 lam hQw


lemma card_filter_eq_angleCount {d : ℕ} (Q : Od d) (J : Set ℝ) [DecidablePred (· ∈ J)] :
    ((eigenangles Q).filter fun θ => θ ∈ J).card = angleCount Q J := by
  unfold angleCount
  convert rfl

lemma neg_one_add_two_gd (n : ℕ) : -1 + 2 * gd n = -Real.cos (alpha / n) := by
  unfold gd; ring

lemma cos_alpha_pos {n : ℕ} (hn : 0 < n) : 0 < Real.cos (alpha / n) := by
  apply Real.cos_pos_of_mem_Ioo
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hα : alpha = Real.pi / 100 := rfl
  have hpos : 0 < alpha / n := by rw [hα]; positivity
  constructor
  · linarith [Real.pi_pos]
  · have : alpha / n ≤ alpha := div_le_self (by rw [hα]; positivity) hnr
    have h2 : alpha < Real.pi / 2 := by rw [hα]; linarith [Real.pi_pos]
    linarith

lemma lamMin_ge_of_count {n : ℕ} (hn : 0 < n) (Q : Od n)
    (hreal : ∀ z ∈ eigenvaluesC Q, z.im ≠ 0)
    (hcount : angleCount Q (Set.Ioc (Real.pi - alpha / n) Real.pi) = 0) :
    -1 + 2 * gd n ≤ BlockBochner.lamMin (Supplement.symPart Q) := by
  by_contra hlt
  push Not at hlt
  have hc := cos_alpha_pos hn
  have hg := neg_one_add_two_gd n
  have hneg : -1 + 2 * gd n < 0 := by linarith
  have hne : (spectrum ℝ (Supplement.symPart Q)).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    unfold BlockBochner.lamMin at hlt
    rw [h0, Real.sInf_empty] at hlt
    linarith
  unfold BlockBochner.lamMin at hlt
  obtain ⟨μ, hμ, hμlt⟩ := exists_lt_of_csInf_lt hne hlt
  have hμge := spectrum_ge Q μ hμ
  rcases hμge.lt_or_eq with hgt | heq
  · -- a genuinely complex eigenvalue close to `-1`
    have hμ1 : μ < 1 := by linarith
    have hmem := eig_of_sym Q μ hμ hgt hμ1
    set lam : ℂ := ⟨μ, √(1 - μ ^ 2)⟩ with hlam
    have him : 0 < lam.im := Real.sqrt_pos.2 (by nlinarith)
    have hnorm := eig_norm Q lam hmem
    have hlam0 : lam ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
    have hE : Complex.arg lam ∈ eigenangles Q := by
      unfold eigenangles
      exact Multiset.mem_map.2 ⟨lam, Multiset.mem_filter.2 ⟨hmem, him⟩, rfl⟩
    have hcos : Real.cos (Complex.arg lam) = μ := by
      rw [Complex.cos_arg hlam0, hnorm, div_one]
    have harg_nn : 0 ≤ Complex.arg lam := Complex.arg_nonneg_iff.2 him.le
    have harg_le : Complex.arg lam ≤ Real.pi := Complex.arg_le_pi lam
    have hJ : Complex.arg lam ∈ Set.Ioc (Real.pi - alpha / n) Real.pi := by
      refine ⟨?_, harg_le⟩
      by_contra hle
      push Not at hle
      have hαn : 0 ≤ alpha / n := by
        have : alpha = Real.pi / 100 := rfl
        rw [this]; positivity
      have := Real.cos_le_cos_of_nonneg_of_le_pi harg_nn (by linarith) hle
      rw [Real.cos_pi_sub, hcos] at this
      linarith
    have hcard := card_filter_eq_angleCount Q (Set.Ioc (Real.pi - alpha / n) Real.pi)
    rw [hcount, Multiset.card_eq_zero] at hcard
    have : Complex.arg lam ∈ (eigenangles Q).filter
        (fun θ => θ ∈ Set.Ioc (Real.pi - alpha / n) Real.pi) := Multiset.mem_filter.2 ⟨hE, hJ⟩
    rw [hcard] at this
    exact Multiset.notMem_zero _ this
  · -- the eigenvalue `-1` would be real
    rw [← heq] at hμ
    have := eig_neg_one_of_sym Q hμ
    exact hreal _ this (by simp)

end FourierRankQLB.Aux39E

namespace FourierRankQLB.L39Copy

open FourierRankQLB MeasureTheory ProbabilityTheory Filter Finset Matrix

lemma det_cases {d : ℕ} (Q : Od d) :
    (Q : Matrix (Fin d) (Fin d) ℝ).det = 1 ∨ (Q : Matrix (Fin d) (Fin d) ℝ).det = -1 := by
  have hQ : (Q : Matrix (Fin d) (Fin d) ℝ) * Matrix.transpose (Q : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff (n := Fin d) (R := ℝ)).mp Q.2
  have := congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  exact mul_self_eq_one_iff.mp this

noncomputable def reflM (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i => if i.val = 0 then -1 else 1

lemma reflM_mem (d : ℕ) : reflM d ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  unfold reflM
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split_ifs <;> norm_num

lemma reflM_det {d : ℕ} (hd : 1 ≤ d) : (reflM d).det = -1 := by
  unfold reflM
  rw [Matrix.det_diagonal]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
  rw [Finset.prod_eq_one]
  · simp
  · intro i hi
    have : i.val ≠ 0 := by
      intro h; apply (Finset.mem_erase.1 hi).1; exact Fin.ext h
    simp [this]

lemma haar_half {d : ℕ} (hd : 1 ≤ d) :
    haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} = 1 / 2 ∧
    haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} = 1 / 2 := by
  set R : Od d := ⟨reflM d, reflM_mem d⟩
  have hdetc : Continuous fun Q : Od d => (Q : Matrix (Fin d) (Fin d) ℝ).det :=
    continuous_subtype_val.matrix_det
  have hm1 : MeasurableSet {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} :=
    measurableSet_eq_fun hdetc.measurable measurable_const
  have hm2 : MeasurableSet {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} :=
    measurableSet_eq_fun hdetc.measurable measurable_const
  have hmul : Measurable fun Q : Od d => R * Q := (continuous_const_mul R).measurable
  have hpre : (fun Q : Od d => R * Q) ⁻¹' {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} =
      {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} := by
    ext Q
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    have : ((R * Q : Od d) : Matrix (Fin d) (Fin d) ℝ) = reflM d * (Q : Matrix (Fin d) (Fin d) ℝ) :=
      rfl
    rw [this, Matrix.det_mul, reflM_det hd]
    constructor <;> intro h <;> linarith
  have heq : haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} =
      haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} := by
    rw [← hpre, ← Measure.map_apply hmul hm1, map_mul_left_eq_self]
  have hunion : {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} ∪
      {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} = Set.univ := by
    ext Q; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]; exact det_cases Q
  have hdisj : Disjoint {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1}
      {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} := by
    rw [Set.disjoint_left]; intro Q h1 h2
    simp only [Set.mem_setOf_eq] at h1 h2; rw [h1] at h2; norm_num at h2
  have htot := measure_union hdisj hm2 (μ := haarO d)
  rw [hunion, measure_univ, heq] at htot
  have h2 : haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} = 1 / 2 := by
    have hne : haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.toReal_eq_toReal_iff' hne (by simp)]
    have := congrArg ENNReal.toReal htot
    rw [ENNReal.toReal_add hne hne, ENNReal.toReal_one] at this
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    linarith
  exact ⟨h2, heq.trans h2⟩

lemma integral_split {d : ℕ} (hd : 1 ≤ d) (f : Od d → ℝ) (hf : Integrable f (haarO d)) :
    ∫ Q, f Q ∂haarO d = (1 / 2) * ∫ Q, f Q ∂muPlus d + (1 / 2) * ∫ Q, f Q ∂muMinus d := by
  obtain ⟨h1, h2⟩ := haar_half hd
  have hdetc : Continuous fun Q : Od d => (Q : Matrix (Fin d) (Fin d) ℝ).det :=
    continuous_subtype_val.matrix_det
  have hm1 : MeasurableSet {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} :=
    measurableSet_eq_fun hdetc.measurable measurable_const
  have hcompl : {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1}ᶜ =
      {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} := by
    ext Q
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
    rcases det_cases Q with h | h <;> rw [h] <;> norm_num
  have e1 : ∫ Q, f Q ∂muPlus d = 2 * ∫ Q in {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1},
      f Q ∂haarO d := by
    unfold muPlus
    rw [ProbabilityTheory.cond, integral_smul_measure, h1]
    simp only [smul_eq_mul]
    congr 1
    rw [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  have e2 : ∫ Q, f Q ∂muMinus d = 2 * ∫ Q in {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1},
      f Q ∂haarO d := by
    unfold muMinus
    rw [ProbabilityTheory.cond, integral_smul_measure, h2]
    simp only [smul_eq_mul]
    congr 1
    rw [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  rw [e1, e2, ← hcompl, ← integral_add_compl hm1 hf]
  ring

lemma rhoPlus_ge {N : ℕ} (θ : ℝ) : 1 / Real.pi ≤ rhoPlus N θ := by
  unfold rhoPlus
  have : 0 ≤ 2 / Real.pi * ∑ j ∈ Finset.Icc 1 (N - 1), Real.cos (j * θ) ^ 2 := by
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

lemma rhoPlus_cont (N : ℕ) : Continuous (rhoPlus N) := by
  unfold rhoPlus
  fun_prop

lemma angleCount_int_plus {N : ℕ} (hN : 1 ≤ N) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ Real.pi) :
    Integrable (fun Q => (angleCount Q (Set.Ioc a b) : ℝ)) (muPlus (2 * N)) := by
  have h2 := (lemma_3_7 hN).2.1 (Set.Ioc a b) measurableSet_Ioc
    (fun x hx => ⟨le_trans ha hx.1.le, le_trans hx.2 hb⟩)
  apply Integrable.of_integral_ne_zero
  rw [h2]
  apply ne_of_gt
  have hge := setIntegral_ge_of_const_le (c := 1 / Real.pi) (μ := volume) (f := rhoPlus N)
    (measurableSet_Ioc (a := a) (b := b))
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (fun x _ => rhoPlus_ge (N := N) x)
    ((rhoPlus_cont N).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hge
  have : 0 < (b - a) * (1 / Real.pi) := by
    apply mul_pos (by linarith); positivity
  linarith

end FourierRankQLB.L39Copy

namespace FourierRankQLB.Aux39F

open FourierRankQLB FourierRankQLB.Aux35 FourierRankQLB.Aux39 FourierRankQLB.Aux39E
open FourierRankQLB.L39Copy MeasureTheory ProbabilityTheory

lemma gd_pos {n : ℕ} (hn : 0 < n) : 0 < gd n := by
  unfold gd
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hα : 0 < alpha / n := by unfold alpha; positivity
  have hα2 : alpha / n ≤ Real.pi := by
    unfold alpha
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hα2 hα
  rw [Real.cos_zero] at this
  linarith

lemma prob_nonneg {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace X]
    (M : POVM X H) (ψ : H) {S : Set X} (hS : MeasurableSet S) : 0 ≤ M.prob ψ S := by
  have := (M.isPositive_eff S hS).re_inner_nonneg_right ψ
  simpa [POVM.prob, RCLike.re_to_complex] using this

lemma prob_le_one {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace X]
    (M : POVM X H) (ψ : H) (hψ : ‖ψ‖ = 1) {S : Set X} (hS : MeasurableSet S) : M.prob ψ S ≤ 1 := by
  have h := povm_prob_mono M ψ hS MeasurableSet.univ (Set.subset_univ S)
  have h1 : M.prob ψ Set.univ = 1 := by
    unfold POVM.prob
    rw [M.eff_univ, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, hψ]
    simp
  linarith

theorem main39 {n : ℕ} (hn : 0 < n) (heven : Even n) {Y : Type} [MeasurableSpace Y]
    (ν : Measure Y) [SigmaFinite ν] (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (hι : Measurable ι)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (A : QueryAlg (Lp W 2 ν) ℝ) (inv : Fin A.T → Bool)
    (hsucc : ∀ Q : Od n, 2 / 3 ≤ A.outcomeProb (Supplement.dirOracles
        (Supplement.matPhaseOracle ν W ι hι (Supplement.symPart Q)) inv)
        {e : ℝ | |e - BlockBochner.lamMin (Supplement.symPart Q)| ≤ gd n / 3}) :
    (n : ℝ) / 4 ≤ A.T := by
  by_contra hlt
  push Not at hlt
  have h4T : 4 * A.T < n := by
    have : (4 * A.T : ℝ) < n := by linarith
    exact_mod_cast this
  obtain ⟨N, hN⟩ := heven
  have hN1 : 1 ≤ N := by omega
  have hn2 : n = 2 * N := by omega
  subst hn2
  have hn1 : 1 ≤ 2 * N := by omega
  set O : Od (2 * N) → Fin A.T → (Lp W 2 ν ≃ₗᵢ[ℂ] Lp W 2 ν) := fun Q =>
    Supplement.dirOracles (Supplement.matPhaseOracle ν W ι hι (Supplement.symPart Q)) inv with hO
  obtain ⟨h3a, _, h3c⟩ := theorem_3_3 (n := 2 * N) A.toQueryCircuit O (fun _ => 2)
    (fun j => cost_sym ι hι inv j)
  set g := gd (2 * N) with hg
  have hgpos : 0 < g := gd_pos (by omega)
  set c : ℝ → Bool := fun e => if -1 + g ≤ e then true else false with hc
  have hcm : Measurable c :=
    Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
      measurable_const
  set M' := povmPush A.meas c hcm with hM'
  have hFm : Measurable fun Q : Od (2 * N) => (Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).det :=
    (Continuous.matrix_det continuous_subtype_val).measurable
  have horth : ∀ f ∈ Ar (2 * N) (2 * ∑ _j : Fin A.T, (2 : ℕ)),
      ∫ Q, (((Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).det : ℝ) : ℂ) * f Q ∂haarO (2 * N) = 0 := by
    intro f hf
    have hsum : (∑ _j : Fin A.T, (2 : ℕ)) = 2 * A.T := by simp [mul_comm]
    rw [hsum] at hf
    have hmono : Ar (2 * N) (2 * (2 * A.T)) ≤ Ar (2 * N) (2 * N - 1) := by
      apply Submodule.topologicalClosure_mono
      apply Submodule.span_mono
      rintro g' ⟨Ξ, hΞ, hg'⟩
      exact ⟨Ξ, hΞ.trans (by omega), hg'⟩
    exact (lemma_3_4 hn1).2.2 f (hmono hf)
  have hhalf := h3c (fun Q => (Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).det) hFm det_pm horth M'
  -- the success function
  set ψ : Od (2 * N) → Lp W 2 ν := fun Q => A.toQueryCircuit.finalState (O Q) with hψ
  set P : Od (2 * N) → ℝ := fun Q => M'.prob (ψ Q)
    {b | boolSign b = (Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).det} with hP
  have hψn : ∀ Q, ‖ψ Q‖ = 1 := fun Q => finalState_norm _ _
  have hpre : ∀ S : Set Bool, MeasurableSet (c ⁻¹' S) := fun S => hcm (MeasurableSet.of_discrete)
  have hP01 : ∀ Q, 0 ≤ P Q ∧ P Q ≤ 1 := fun Q =>
    ⟨prob_nonneg A.meas (ψ Q) (hpre _), prob_le_one A.meas (ψ Q) (hψn Q) (hpre _)⟩
  have hsuccm : ∀ L : ℝ, MeasurableSet {e : ℝ | |e - L| ≤ g / 3} := fun L =>
    measurableSet_le ((measurable_id.sub measurable_const).abs) measurable_const
  have hPneg : ∀ Q : Od (2 * N), (Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).det = -1 →
      2 / 3 ≤ P Q := by
    intro Q hdet
    have hL := lamMin_det_neg Q hdet
    have h1 := hsucc Q
    rw [hL] at h1
    have hsub : {e : ℝ | |e - -1| ≤ gd (2 * N) / 3} ⊆
        c ⁻¹' {b | boolSign b = (Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).det} := by
      intro e he
      simp only [Set.mem_setOf_eq] at he
      simp only [Set.mem_preimage, Set.mem_setOf_eq, hc, hdet]
      have : ¬ (-1 + g ≤ e) := by
        rw [abs_le] at he
        rw [← hg] at he
        linarith [he.2]
      rw [if_neg this]
      simp [boolSign]
    exact h1.trans (povm_prob_mono A.meas (ψ Q) (hsuccm (-1)) (hpre _) hsub)
  have hPpos : ∀ Q : Od (2 * N), (Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).det = 1 →
      -1 + 2 * g ≤ BlockBochner.lamMin (Supplement.symPart Q) → 2 / 3 ≤ P Q := by
    intro Q hdet hL
    have h1 := hsucc Q
    have hsub : {e : ℝ | |e - BlockBochner.lamMin (Supplement.symPart Q)| ≤ gd (2 * N) / 3} ⊆
        c ⁻¹' {b | boolSign b = (Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).det} := by
      intro e he
      simp only [Set.mem_setOf_eq] at he
      simp only [Set.mem_preimage, Set.mem_setOf_eq, hc, hdet]
      have : -1 + g ≤ e := by
        rw [abs_le] at he
        rw [← hg] at he
        linarith [he.1]
      rw [if_pos this]
      simp [boolSign]
    exact h1.trans (povm_prob_mono A.meas (ψ Q) (hsuccm _) (hpre _) hsub)
  -- measurability and integrability
  obtain ⟨Φ, _, hΦ⟩ := h3a
  have hψm : AEStronglyMeasurable ψ (haarO (2 * N)) := (Lp.aestronglyMeasurable Φ).congr hΦ
  have hcont : ∀ S : Set ℝ, Continuous fun v : Lp W 2 ν => A.meas.prob v S := by
    intro S
    unfold POVM.prob
    exact Complex.continuous_re.comp (continuous_id.inner (A.meas.eff S).continuous)
  set s1 := {Q : Od (2 * N) | (Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).det = 1} with hs1
  have hs1m : MeasurableSet s1 := measurableSet_eq_fun hFm measurable_const
  have hPeq : P = s1.indicator (fun Q => A.meas.prob (ψ Q) (c ⁻¹' {b | boolSign b = 1})) +
      s1ᶜ.indicator (fun Q => A.meas.prob (ψ Q) (c ⁻¹' {b | boolSign b = -1})) := by
    funext Q
    simp only [Pi.add_apply, Set.indicator_apply, Set.mem_compl_iff, hs1, Set.mem_setOf_eq, hP]
    rcases det_pm Q with h | h
    · rw [if_pos h, if_neg (not_not.2 h), add_zero, h]; rfl
    · have h' : (Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).det ≠ 1 := by rw [h]; norm_num
      rw [if_neg h', if_pos h', zero_add, h]; rfl
  have hPm : AEStronglyMeasurable P (haarO (2 * N)) := by
    rw [hPeq]
    exact (((hcont _).comp_aestronglyMeasurable hψm).indicator hs1m).add
      (((hcont _).comp_aestronglyMeasurable hψm).indicator hs1m.compl)
  have hPint : ∀ μ : Measure (Od (2 * N)), IsFiniteMeasure μ → μ ≪ haarO (2 * N) →
      Integrable P μ := by
    intro μ _ hac
    refine memLp_one_iff_integrable.1 (MemLp.of_bound (hPm.mono_ac hac) 1
      (Filter.Eventually.of_forall fun Q => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hP01 Q).1]
    exact (hP01 Q).2
  obtain ⟨hh1, hh2⟩ := haar_half (d := 2 * N) hn1
  have hPprob : IsProbabilityMeasure (muPlus (2 * N)) := by
    unfold muPlus; exact cond_isProbabilityMeasure (by rw [hh1]; norm_num)
  have hMprob : IsProbabilityMeasure (muMinus (2 * N)) := by
    unfold muMinus; exact cond_isProbabilityMeasure (by rw [hh2]; norm_num)
  have hsplit := integral_split hn1 P (hPint _ inferInstance (Measure.AbsolutelyContinuous.refl _))
  have hset2 : MeasurableSet {Q : Od (2 * N) | (Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).det = -1} :=
    measurableSet_eq_fun hFm measurable_const
  -- the reflection component
  have hminus : 2 / 3 ≤ ∫ Q, P Q ∂muMinus (2 * N) := by
    have hmem : ∀ᵐ Q ∂muMinus (2 * N), Q ∈ {Q : Od (2 * N) |
        (Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).det = -1} := by
      unfold muMinus; exact ae_cond_mem hset2
    have hae : ∀ᵐ Q ∂muMinus (2 * N), (2 / 3 : ℝ) ≤ P Q := by
      filter_upwards [hmem] with Q hQ
      exact hPneg Q hQ
    have := integral_mono_ae (integrable_const (2 / 3 : ℝ))
      (hPint _ inferInstance (by unfold muMinus; exact cond_absolutelyContinuous)) hae
    rwa [integral_const, probReal_univ, one_smul] at this
  -- the rotation component
  set J := Set.Ioc (Real.pi - alpha / (2 * N : ℕ)) Real.pi with hJ
  have hαn : 0 < alpha / (2 * N : ℕ) := by unfold alpha; positivity
  have hαn2 : alpha / (2 * N : ℕ) ≤ Real.pi := by
    unfold alpha
    have : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hn1
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have hcnt_int : Integrable (fun Q => (angleCount Q J : ℝ)) (muPlus (2 * N)) :=
    angleCount_int_plus hN1 _ _ (by linarith) (by linarith) le_rfl
  have hcnt : ∫ Q, (angleCount Q J : ℝ) ∂muPlus (2 * N) ≤ 1 / 100 := by
    have h8 := ((lemma_3_7 hN1).2.2.2.2.2.2.2 J measurableSet_Ioc
      (fun x hx => ⟨by linarith [hx.1], hx.2⟩)).1
    have hvol : MeasureTheory.volume.real J = alpha / (2 * N : ℕ) := by
      rw [hJ, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [hvol] at h8
    have : ((2 * N : ℕ) : ℝ) * (alpha / (2 * N : ℕ)) / Real.pi = 1 / 100 := by
      have hpos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N)
      unfold alpha
      field_simp
    linarith
  have hplus : 2 / 3 * (1 - 1 / 100) ≤ ∫ Q, P Q ∂muPlus (2 * N) := by
    have hmem : ∀ᵐ Q ∂muPlus (2 * N), Q ∈ {Q : Od (2 * N) |
        (Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).det = 1} := by
      unfold muPlus; exact ae_cond_mem hs1m
    have hae : ∀ᵐ Q ∂muPlus (2 * N), 2 / 3 * (1 - (angleCount Q J : ℝ)) ≤ P Q := by
      filter_upwards [hmem, (lemma_3_7 hN1).1] with Q hQ hQN
      by_cases h0 : angleCount Q J = 0
      · have hreal := no_real_roots Q (by rw [hQN]; ring)
        have hL := lamMin_ge_of_count (by omega) Q hreal h0
        have := hPpos Q hQ hL
        rw [h0]; simpa using this
      · have h1 : (1 : ℝ) ≤ angleCount Q J := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
        have := (hP01 Q).1
        nlinarith
    have hint2 : Integrable (fun Q => 2 / 3 * (1 - (angleCount Q J : ℝ))) (muPlus (2 * N)) :=
      ((integrable_const 1).sub hcnt_int).const_mul _
    have := integral_mono_ae hint2
      (hPint _ inferInstance (by unfold muPlus; exact cond_absolutelyContinuous)) hae
    rw [integral_const_mul, integral_sub (integrable_const 1) hcnt_int, integral_const,
      probReal_univ, one_smul] at this
    nlinarith
  have hfinal : ∫ Q, P Q ∂haarO (2 * N) = 1 / 2 := hhalf
  rw [hsplit] at hfinal
  linarith

end FourierRankQLB.Aux39F

open FourierRankQLB
open Supplement

/-- Theorem 3.9 (high-accuracy minimum-eigenvalue lower bound), as a reduction to `lemma_3_7`
(eigenangle statistics), `theorem_3_3` (Fourier-rank polynomial method) and `lemma_3_4`. -/
theorem solution {n : ℕ} (hn : 0 < n) (heven : Even n) {Y : Type} [MeasurableSpace Y]
    (ν : Measure Y) [SigmaFinite ν] (ι : Y → (Fin n → ℝ) × (Fin n → ℝ)) (hι : Measurable ι)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (A : QueryAlg (Lp W 2 ν) ℝ) (inv : Fin A.T → Bool)
    (hsucc : ∀ Q : Od n, 2 / 3 ≤ A.outcomeProb (dirOracles (matPhaseOracle ν W ι hι (symPart Q)) inv)
        {e : ℝ | |e - BlockBochner.lamMin (symPart Q)| ≤ gd n / 3}) :
    (n : ℝ) / 4 ≤ A.T :=
  FourierRankQLB.Aux39F.main39 hn heven ν ι hι A inv hsucc
