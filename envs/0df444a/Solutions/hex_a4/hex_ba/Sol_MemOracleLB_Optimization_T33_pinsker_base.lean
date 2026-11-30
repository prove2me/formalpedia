-- Prove2me | solution 1 for MemOracleLB.Optimization.T33.pinsker_base
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:27:31.300402+00:00
-- url     : https://prove2.me/submissions/613f8d03-e88b-4145-90da-16eea47432be

import Mathlib
import Definitions.hex_12.hex_f7.Def_MemOracleLB_Optimization_Probability
import Theorems.hex_ef.hex_c8.Thm_SubdetDiameter_Gauss_stdGaussian_density
import Theorems.hex_46.hex_0c.Thm_BanditAlgorithm_pinsker_inequality_total_variation

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.T33PB
open MemOracleLB.Optimization

lemma stdGaussian_ac (d : ℕ) : stdGaussian (E d) ≪ volume := by
  rw [SubdetDiameter.Gauss.stdGaussian_density d]
  exact withDensity_absolutelyContinuous _ _

lemma ac_of_entropy {d : ℕ} (μ : Measure (E d)) (h : gaussianEntropy μ ≠ ⊤) : μ ≪ volume :=
  (klDiv_ne_top_iff.1 h).1.trans (stdGaussian_ac d)

lemma measurable_sign : Measurable Real.sign := by
  have : Real.sign = fun r : ℝ => if r < 0 then -1 else if 0 < r then 1 else 0 := rfl
  rw [this]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

/-- Proper submodules are null for absolutely continuous laws. -/
lemma null_submodule {d : ℕ} (μ : Measure (E d)) (hac : μ ≪ volume) (s : Submodule ℝ (E d))
    (hs : s ≠ ⊤) : μ s = 0 :=
  hac (Measure.addHaar_submodule volume s hs)

lemma null_not_li : ∀ (k d : ℕ), k ≤ d → ∀ (ν : Fin k → Measure (E d)),
    (∀ j, IsProbabilityMeasure (ν j)) → (∀ j, ν j ≪ volume) →
    Measure.pi ν {Y | ¬ LinearIndependent ℝ Y} = 0 := by
  intro k
  induction k with
  | zero =>
    intro d _ ν _ _
    have : {Y : Fin 0 → E d | ¬ LinearIndependent ℝ Y} = ∅ := by
      ext Y; simp [linearIndependent_empty_type]
    simp [this]
  | succ k ih =>
    intro d hk ν hν hac
    haveI := hν
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => E d) (Fin.last k)
    have hmp := measurePreserving_piFinSuccAbove ν (Fin.last k)
    set S := {Y : Fin (k + 1) → E d | ¬ LinearIndependent ℝ Y}
    have hS : MeasurableSet S := by
      have : S = {Y : Fin (k + 1) → E d | LinearIndependent ℝ Y}ᶜ := rfl
      rw [this]
      exact (isOpen_setOfPred_linearIndependent).measurableSet.compl
    have hT : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS
    have h1 : Measure.pi ν S = ((ν (Fin.last k)).prod
        (Measure.pi fun j => ν ((Fin.last k).succAbove j))) (e.symm ⁻¹' S) := by
      rw [← hmp.map_eq, e.map_apply]
      congr 1
      ext Y; simp
    rw [h1, Measure.prod_apply_symm hT]
    set ν' := fun j => ν ((Fin.last k).succAbove j)
    have hν' : ∀ j, IsProbabilityMeasure (ν' j) := fun j => hν _
    have hac' : ∀ j, ν' j ≪ volume := fun j => hac _
    have hnull := ih d (by omega) ν' hν' hac'
    refine le_antisymm ?_ bot_le
    calc ∫⁻ Y, ν (Fin.last k) ((fun a => (a, Y)) ⁻¹' (e.symm ⁻¹' S)) ∂(Measure.pi ν')
        ≤ ∫⁻ Y, {Y : Fin k → E d | ¬ LinearIndependent ℝ Y}.indicator 1 Y ∂(Measure.pi ν') := by
          refine lintegral_mono fun Y => ?_
          by_cases hY : LinearIndependent ℝ Y
          · have hsec : (fun a => (a, Y)) ⁻¹' (e.symm ⁻¹' S) ⊆
                (Submodule.span ℝ (Set.range Y) : Set (E d)) := by
              intro a ha
              simp only [Set.mem_preimage, S, Set.mem_setOf_eq] at ha
              have he : e.symm (a, Y) = Fin.snoc Y a := by
                simp [e, MeasurableEquiv.piFinSuccAbove]
                rfl
              rw [he, linearIndependent_finSnoc] at ha
              by_contra hc
              exact ha ⟨hY, hc⟩
            have hne : Submodule.span ℝ (Set.range Y) ≠ ⊤ := by
              intro htop
              have h1 := finrank_range_le_card (R := ℝ) Y
              unfold Set.finrank at h1
              rw [htop, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin] at h1
              omega
            have := null_submodule _ (hac (Fin.last k)) _ hne
            rw [measure_mono_null hsec this]
            exact bot_le
          · simp [hY]
            exact prob_le_one
      _ = Measure.pi ν' {Y : Fin k → E d | ¬ LinearIndependent ℝ Y} := by
          rw [lintegral_indicator_one₀]
          have : {Y : Fin k → E d | ¬ LinearIndependent ℝ Y} =
              {Y : Fin k → E d | LinearIndependent ℝ Y}ᶜ := rfl
          rw [this]
          exact (isOpen_setOfPred_linearIndependent).measurableSet.compl.nullMeasurableSet
      _ = 0 := hnull

/-- Row matrix. -/
def rowM {d : ℕ} (X : Fin d → E d) : Matrix (Fin d) (Fin d) ℝ := fun i j => X i j

lemma det_ne_zero_of_li {d : ℕ} (X : Fin d → E d) (h : LinearIndependent ℝ X) :
    (rowM X).det ≠ 0 := by
  have h2 : LinearIndependent ℝ (fun i => rowM X i) := by
    have := h.map' (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).ker
    exact this
  have h3 := Matrix.linearIndependent_rows_iff_isUnit.1 h2
  exact ((Matrix.isUnit_iff_isUnit_det _).1 h3).ne_zero

lemma det_zero_null {d : ℕ} (μ : Fin d → Measure (E d)) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (hac : ∀ i, μ i ≪ volume) : Measure.pi μ {X | (rowM X).det = 0} = 0 := by
  refine measure_mono_null ?_ (null_not_li d d le_rfl μ hμ hac)
  intro X hX hli
  exact det_ne_zero_of_li X hli hX

/-- The determinant as a linear functional of row `i`. -/
noncomputable def phiL {d : ℕ} (X : Fin d → E d) (i : Fin d) : E d →ₗ[ℝ] ℝ where
  toFun v := ((rowM X).updateRow i (fun c => v c)).det
  map_add' u v := by
    rw [← Matrix.det_updateRow_add]; congr 2
  map_smul' c v := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← Matrix.det_updateRow_smul]; congr 2

lemma rowM_update {d : ℕ} (X : Fin d → E d) (i : Fin d) (v : E d) :
    rowM (Function.update X i v) = (rowM X).updateRow i (fun c => v c) := by
  ext r c
  by_cases h : r = i
  · subst h; simp [rowM]
  · simp [rowM, Function.update_of_ne h, Matrix.updateRow_ne h]

lemma det_update_eq_phi {d : ℕ} (X : Fin d → E d) (i : Fin d) (v : E d) :
    (rowM (Function.update X i v)).det = phiL X i v := by
  rw [rowM_update]; rfl

lemma phiL_update {d : ℕ} (X : Fin d → E d) (i : Fin d) (w : E d) :
    phiL (Function.update X i w) i = phiL X i := by
  ext v
  show ((rowM (Function.update X i w)).updateRow i _).det = ((rowM X).updateRow i _).det
  rw [rowM_update, Matrix.updateRow_idem]

lemma det_eq_phi {d : ℕ} (X : Fin d → E d) (i : Fin d) : (rowM X).det = phiL X i (X i) := by
  rw [← det_update_eq_phi, Function.update_eq_self]

lemma pfs_symm_self {m n : ℕ} (i : Fin (n + 1)) (a : E m) (Y : Fin n → E m) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E m) i).symm (a, Y) i = a := by
  show Fin.insertNth (α := fun _ => E m) i a Y i = a; simp

lemma pfs_symm_succAbove {m n : ℕ} (i : Fin (n + 1)) (a : E m) (Y : Fin n → E m) (j : Fin n) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E m) i).symm (a, Y) (i.succAbove j)
      = Y j := by
  show Fin.insertNth (α := fun _ => E m) i a Y (i.succAbove j) = Y j; simp

lemma pfs_apply_snd {m n : ℕ} (i : Fin (n + 1)) (X : Fin (n + 1) → E m) (j : Fin n) :
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E m) i) X).2 j = X (i.succAbove j) :=
  rfl

/-- The Gaussian halfspace probability. -/
lemma gauss_half {d : ℕ} (φ : E d →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) :
    (stdGaussian (E d)).real {v | 0 < φ v} = 1 / 2 ∧
      (stdGaussian (E d)).real {v | φ v < 0} = 1 / 2 ∧
      (stdGaussian (E d)).real {v | φ v ≤ 0} = 1 / 2 ∧
      (stdGaussian (E d)).real {v | 0 ≤ φ v} = 1 / 2 := by
  set γ := stdGaussian (E d)
  have hφc : Continuous φ := LinearMap.continuous_of_finiteDimensional φ
  have hker : γ {v | φ v = 0} = 0 := by
    have hne : LinearMap.ker φ ≠ ⊤ := by
      intro h; apply hφ; ext v
      have : v ∈ LinearMap.ker φ := by rw [h]; trivial
      simpa using this
    have := null_submodule γ (stdGaussian_ac d) _ hne
    have hs : ({v | φ v = 0} : Set (E d)) = (LinearMap.ker φ : Set (E d)) := by ext; simp
    rw [hs]; exact this
  have hneg : γ.map (fun v => -v) = γ := by
    have := stdGaussian_map (E := E d) (LinearIsometryEquiv.neg ℝ (E := E d))
    simpa using this
  have hsym : γ {v | φ v < 0} = γ {v | 0 < φ v} := by
    conv_rhs => rw [← hneg]
    rw [Measure.map_apply (by fun_prop) (measurableSet_lt measurable_const hφc.measurable)]
    congr 1; ext v; simp
  have hm1 : MeasurableSet {v | 0 < φ v} := measurableSet_lt measurable_const hφc.measurable
  have hm2 : MeasurableSet {v | φ v < 0} := measurableSet_lt hφc.measurable measurable_const
  have hm3 : MeasurableSet {v | φ v = 0} := measurableSet_eq_fun hφc.measurable measurable_const
  have hsum : γ {v | 0 < φ v} + γ {v | φ v < 0} + γ {v | φ v = 0} = 1 := by
    rw [← measure_union _ hm2, ← measure_union _ hm3]
    · have : {v | 0 < φ v} ∪ {v | φ v < 0} ∪ {v | φ v = 0} = Set.univ := by
        ext v; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        rcases lt_trichotomy (φ v) 0 with h | h | h <;> simp [h]
      rw [this, measure_univ]
    · rw [Set.disjoint_left]; intro v hv hv'
      simp only [Set.mem_union, Set.mem_setOf_eq] at hv hv'
      rcases hv with h | h <;> linarith
    · rw [Set.disjoint_left]; intro v hv hv'
      simp only [Set.mem_setOf_eq] at hv hv'; linarith
  rw [hker, add_zero, hsym] at hsum
  have hhalf : γ {v | 0 < φ v} = 1 / 2 := by
    have h2 : (2 : ℝ≥0∞) * γ {v | 0 < φ v} = 1 := by rw [two_mul]; exact hsum
    rw [ENNReal.eq_div_iff (by norm_num) (by norm_num), h2]
  have hle : γ {v | φ v ≤ 0} = γ {v | φ v < 0} := by
    have : {v | φ v ≤ 0} = {v | φ v < 0} ∪ {v | φ v = 0} := by
      ext v; simp [le_iff_lt_or_eq]
    rw [this, measure_union _ hm3, hker, add_zero]
    rw [Set.disjoint_left]; intro v hv hv'; simp only [Set.mem_setOf_eq] at hv hv'; linarith
  have hge : γ {v | 0 ≤ φ v} = γ {v | 0 < φ v} := by
    have : {v | 0 ≤ φ v} = {v | 0 < φ v} ∪ {v | φ v = 0} := by
      ext v; simp only [Set.mem_setOf_eq, Set.mem_union]
      constructor
      · intro h; rcases h.lt_or_eq with h | h
        · left; exact h
        · right; exact h.symm
      · rintro (h | h) <;> linarith [h.le]
    rw [this, measure_union _ hm3, hker, add_zero]
    rw [Set.disjoint_left]; intro v hv hv'; simp only [Set.mem_setOf_eq] at hv hv'; linarith
  simp only [Measure.real, hle, hge, hsym, hhalf]
  norm_num

/-- Inner bound: two independent draws give different signs with probability ≥ 1/2 - k. -/
lemma inner_bound {d : ℕ} (μ : Measure (E d)) [IsProbabilityMeasure μ]
    (hK : gaussianEntropy μ ≠ ⊤) (φ : E d →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) :
    ENNReal.ofReal (1 / 2 - (gaussianEntropy μ).toReal) ≤
      ∫⁻ a, μ {b | Real.sign (φ a) ≠ Real.sign (φ b)} ∂μ := by
  have hφc : Continuous φ := LinearMap.continuous_of_finiteDimensional φ
  have hm1 : MeasurableSet {v | 0 < φ v} := measurableSet_lt measurable_const hφc.measurable
  have hm2 : MeasurableSet {v | φ v < 0} := measurableSet_lt hφc.measurable measurable_const
  have hm3 : MeasurableSet {v | φ v = 0} := measurableSet_eq_fun hφc.measurable measurable_const
  have hker : μ {v | φ v = 0} = 0 := by
    have hne : LinearMap.ker φ ≠ ⊤ := by
      intro h; apply hφ; ext v
      have : v ∈ LinearMap.ker φ := by rw [h]; trivial
      simpa using this
    have := null_submodule μ (ac_of_entropy μ hK) _ hne
    have hs : ({v | φ v = 0} : Set (E d)) = (LinearMap.ker φ : Set (E d)) := by ext; simp
    rw [hs]; exact this
  set p := μ {v | 0 < φ v}
  set q := μ {v | φ v < 0}
  -- pointwise lower bound
  have hpt : ∀ a, {v | 0 < φ v}.indicator (fun _ => q) a + {v | φ v < 0}.indicator (fun _ => p) a
      ≤ μ {b | Real.sign (φ a) ≠ Real.sign (φ b)} := by
    intro a
    rcases lt_trichotomy (φ a) 0 with h | h | h
    · have h1 : a ∉ {v | 0 < φ v} := by simp only [Set.mem_setOf_eq]; linarith
      rw [Set.indicator_of_notMem h1, Set.indicator_of_mem (show a ∈ {v | φ v < 0} from h), zero_add]
      apply measure_mono
      intro b hb; simp only [Set.mem_setOf_eq] at hb ⊢
      rw [Real.sign_of_neg h, Real.sign_of_pos hb]; norm_num
    · have h1 : a ∉ {v | 0 < φ v} := by simp only [Set.mem_setOf_eq]; linarith
      have h2 : a ∉ {v | φ v < 0} := by simp only [Set.mem_setOf_eq]; linarith
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, zero_add]; exact bot_le
    · rw [Set.indicator_of_mem (show a ∈ {v | 0 < φ v} from h),
        Set.indicator_of_notMem (show a ∉ {v | φ v < 0} by simp only [Set.mem_setOf_eq]; linarith),
        add_zero]
      apply measure_mono
      intro b hb; simp only [Set.mem_setOf_eq] at hb ⊢
      rw [Real.sign_of_pos h, Real.sign_of_neg hb]; norm_num
  have hint : ∫⁻ a, ({v | 0 < φ v}.indicator (fun _ => q) a + {v | φ v < 0}.indicator (fun _ => p) a) ∂μ
      = q * p + p * q := by
    rw [lintegral_add_left (measurable_const.indicator hm1), lintegral_indicator hm1,
      lintegral_indicator hm2, setLIntegral_const, setLIntegral_const]
  have hlow : q * p + p * q ≤ ∫⁻ a, μ {b | Real.sign (φ a) ≠ Real.sign (φ b)} ∂μ := by
    rw [← hint]; exact lintegral_mono hpt
  refine le_trans ?_ hlow
  -- real arithmetic
  have hpq : p + q = 1 := by
    have hsum : p + q + μ {v | φ v = 0} = 1 := by
      rw [← measure_union _ hm2, ← measure_union _ hm3]
      · have : {v | 0 < φ v} ∪ {v | φ v < 0} ∪ {v | φ v = 0} = Set.univ := by
          ext v; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
          rcases lt_trichotomy (φ v) 0 with h | h | h <;> simp [h]
        rw [this, measure_univ]
      · rw [Set.disjoint_left]; intro v hv hv'
        simp only [Set.mem_union, Set.mem_setOf_eq] at hv hv'
        rcases hv with h | h <;> linarith
      · rw [Set.disjoint_left]; intro v hv hv'
        simp only [Set.mem_setOf_eq] at hv hv'; linarith
    rwa [hker, add_zero] at hsum
  have hpfin : p ≠ ⊤ := measure_ne_top _ _
  have hqfin : q ≠ ⊤ := measure_ne_top _ _
  set k := (gaussianEntropy μ).toReal with hk
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  set s := Real.sqrt (k / 2)
  have hs2 : s ^ 2 = k / 2 := Real.sq_sqrt (by positivity)
  obtain ⟨g1, g2, g3, g4⟩ := gauss_half φ hφ
  have hP1 := BanditAlgorithm.pinsker_inequality_total_variation μ (stdGaussian (E d)) hm1 hK
  have hP2 := BanditAlgorithm.pinsker_inequality_total_variation μ (stdGaussian (E d)) hm2 hK
  have hc1 : {v | 0 < φ v}ᶜ = {v | φ v ≤ 0} := by ext v; simp
  have hc2 : {v | φ v < 0}ᶜ = {v | 0 ≤ φ v} := by ext v; simp
  rw [hc1, g3] at hP1
  rw [hc2, g4] at hP2
  change 1 - s ≤ p.toReal + 1 / 2 at hP1
  change 1 - s ≤ q.toReal + 1 / 2 at hP2
  have hpqr : p.toReal + q.toReal = 1 := by
    rw [← ENNReal.toReal_add hpfin hqfin, hpq]; simp
  have hreal : 1 / 2 - k ≤ q.toReal * p.toReal + p.toReal * q.toReal := by
    nlinarith
  rw [show q * p + p * q = ENNReal.ofReal (q.toReal * p.toReal + p.toReal * q.toReal) by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hpfin, ENNReal.ofReal_toReal hqfin]]
  exact ENNReal.ofReal_le_ofReal hreal

lemma flip_ge {d : ℕ} (μ : Fin d → Measure (E d)) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (hK : ∀ i, gaussianEntropy (μ i) ≠ ⊤) (i : Fin d) :
    1 / 2 - (gaussianEntropy (μ i)).toReal ≤ flip μ i := by
  haveI := hμ
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := i.pos; omega⟩
  have hac : ∀ j, μ j ≪ volume := fun j => ac_of_entropy _ (hK j)
  set F := {p : (Fin (n + 1) → E (n + 1)) × E (n + 1) |
    determinantSign p.1 ≠ determinantSign (Function.update p.1 i p.2)}
  have hdetc : Continuous (fun X : Fin (n + 1) → E (n + 1) => (rowM X).det) := by
    unfold rowM; fun_prop
  have hF : MeasurableSet F := by
    have h1 : Measurable (fun p : (Fin (n + 1) → E (n + 1)) × E (n + 1) => determinantSign p.1) :=
      measurable_sign.comp (hdetc.measurable.comp measurable_fst)
    have h2 : Measurable (fun p : (Fin (n + 1) → E (n + 1)) × E (n + 1) =>
        determinantSign (Function.update p.1 i p.2)) := by
      refine measurable_sign.comp (hdetc.measurable.comp ?_)
      exact (continuous_fst.update i continuous_snd).measurable
    exact (measurableSet_eq_fun h1 h2).compl
  -- main ENNReal bound
  have hmain : ENNReal.ofReal (1 / 2 - (gaussianEntropy (μ i)).toReal) ≤
      ((Measure.pi μ).prod (μ i)) F := by
    rw [Measure.prod_apply hF]
    set G : (Fin (n + 1) → E (n + 1)) → ℝ≥0∞ := fun X => μ i (Prod.mk X ⁻¹' F)
    have hG : Measurable G := measurable_measure_prodMk_left hF
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E (n + 1)) i
    have hmp := measurePreserving_piFinSuccAbove μ i
    set π' := Measure.pi fun j => μ (i.succAbove j)
    have hpi : Measure.pi μ = ((μ i).prod π').map e.symm := by
      rw [← hmp.map_eq, Measure.map_map e.symm.measurable e.measurable]
      simp
    rw [hpi, lintegral_map_equiv G e.symm,
      lintegral_prod_symm (fun z => G (e.symm z)) (hG.comp e.symm.measurable).aemeasurable]
    -- a.e. nonvanishing functional
    set ψ : (Fin n → E (n + 1)) → (E (n + 1) →ₗ[ℝ] ℝ) := fun Y => phiL (e.symm (0, Y)) i
    have hae : ∀ᵐ Y ∂π', ψ Y ≠ 0 := by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      have hsub : e ⁻¹' (Set.univ ×ˢ {Y | ψ Y = 0}) ⊆ {X | (rowM X).det = 0} := by
        intro X hX
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, Set.mem_setOf_eq] at hX ⊢
        have hXe : X = Function.update (e.symm (0, (e X).2)) i (X i) := by
          funext r
          by_cases hr : r = i
          · subst hr; simp
          · rw [Function.update_of_ne hr]
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
            simp only [e, pfs_symm_succAbove, pfs_apply_snd]
        have hX' : phiL (e.symm (0, (e X).2)) i = 0 := hX
        rw [det_eq_phi X i, hXe, phiL_update, hX']
        simp
      have h0 := det_zero_null μ hμ hac
      have h1 : ((μ i).prod π') (Set.univ ×ˢ {Y | ψ Y = 0}) = 0 := by
        rw [← hmp.map_eq, e.map_apply]
        exact measure_mono_null hsub h0
      rw [Measure.prod_prod, measure_univ, one_mul] at h1
      exact h1
    calc ENNReal.ofReal (1 / 2 - (gaussianEntropy (μ i)).toReal)
        = ∫⁻ _Y, ENNReal.ofReal (1 / 2 - (gaussianEntropy (μ i)).toReal) ∂π' := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ Y, ∫⁻ a, G (e.symm (a, Y)) ∂(μ i) ∂π' := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with Y hY
          refine (inner_bound (μ i) (hK i) (ψ Y) hY).trans (le_of_eq ?_)
          refine lintegral_congr fun a => ?_
          simp only [G, F]
          congr 1
          ext b
          simp only [Set.mem_preimage, Set.mem_setOf_eq, determinantSign]
          have hX : e.symm (a, Y) = Function.update (e.symm (0, Y)) i a := by
            funext r
            by_cases hr : r = i
            · subst hr; simp only [e, pfs_symm_self, Function.update_self]
            · rw [Function.update_of_ne hr]
              obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
              simp only [e, pfs_symm_succAbove]
          have hA : (fun i' j => e.symm (a, Y) i' j) = rowM (e.symm (a, Y)) := rfl
          have hB : (fun i' j => (Function.update (e.symm (a, Y)) i b) i' j) =
              rowM (Function.update (e.symm (a, Y)) i b) := rfl
          rw [hA, hB, det_update_eq_phi, det_eq_phi, hX, phiL_update]
          simp [ψ]
  have hfin : ((Measure.pi μ).prod (μ i)) F ≠ ⊤ := measure_ne_top _ _
  unfold flip
  change _ ≤ (((Measure.pi μ).prod (μ i)) F).toReal
  calc 1 / 2 - (gaussianEntropy (μ i)).toReal
      ≤ (ENNReal.ofReal (1 / 2 - (gaussianEntropy (μ i)).toReal)).toReal := by
        rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
    _ ≤ _ := ENNReal.toReal_mono hfin hmain

end MemOracleLB.Optimization.T33PB

open MemOracleLB.Optimization MemOracleLB.Optimization.T33PB in
theorem solution {d : ℕ} (hd : 1 ≤ d) (μ : Fin d → Measure (E d))
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (hK : ∀ i, gaussianEntropy (μ i) ≠ ⊤) :
    1 ≤ 2 * averageFlip μ + 2 * (∑ i, (gaussianEntropy (μ i)).toReal) / d := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hsum : ∑ i, (1 / 2 - (gaussianEntropy (μ i)).toReal) ≤ ∑ i, flip μ i :=
    Finset.sum_le_sum fun i _ => flip_ge μ hμ hK i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  unfold averageFlip
  have key : 2 * ((∑ i, flip μ i) / d) + (2 * ∑ i, (gaussianEntropy (μ i)).toReal) / d
      = (2 * ∑ i, flip μ i + 2 * ∑ i, (gaussianEntropy (μ i)).toReal) / d := by ring
  rw [key, le_div_iff₀ hdpos]
  linarith
