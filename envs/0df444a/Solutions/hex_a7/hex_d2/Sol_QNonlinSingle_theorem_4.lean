-- Prove2me | solution 1 for QNonlinSingle.theorem_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:46:55.762366+00:00
-- url     : https://prove2.me/submissions/b92f452a-1b1b-4920-9e08-ae70cd1e7574
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
import Definitions.hex_06.hex_58.Def_QNonlinSingle_PTME
import Theorems.hex_71.hex_c0.Thm_QNonlinSingle_lemma_S17
import Theorems.hex_d5.hex_a4.Thm_QNonlinSingle_lemma_S18
import Theorems.hex_c3.hex_1b.Thm_QNonlinSingle_lemma_S20
open MeasureTheory Matrix
open scoped ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

open QNonlinSingle
open RandomGateDesign.MasterBound

namespace PTAux

variable {nA1 nB : ℕ}

/-- Indicator of the `A₁`-outcome `b`. -/
def chi (b : Fin (2 ^ nA1)) (p : Fin (dimA nA1 nB) × Fin (2 ^ nB)) : ℂ :=
  if (splitA nA1 nB p.1).1 = b then 1 else 0

/-- Swap of the `A₂` and `B` registers. -/
def tauF (p : Fin (dimA nA1 nB) × Fin (2 ^ nB)) : Fin (dimA nA1 nB) × Fin (2 ^ nB) :=
  ((splitA nA1 nB).symm ((splitA nA1 nB p.1).1, p.2), (splitA nA1 nB p.1).2)

lemma tauF_tauF (p : Fin (dimA nA1 nB) × Fin (2 ^ nB)) : tauF (tauF p) = p := by
  unfold tauF
  simp only [Equiv.apply_symm_apply]
  apply Prod.ext
  · simp only
    rw [Equiv.symm_apply_eq]
  · rfl

def tau : Equiv.Perm (Fin (dimA nA1 nB) × Fin (2 ^ nB)) :=
  { toFun := tauF, invFun := tauF, left_inv := tauF_tauF, right_inv := tauF_tauF }

lemma chi_tau (b : Fin (2 ^ nA1)) (p : Fin (dimA nA1 nB) × Fin (2 ^ nB)) :
    chi b (tauF p) = chi b p := by
  unfold chi tauF
  simp only [Equiv.apply_symm_apply]

lemma eq_iff_split (p q : Fin (dimA nA1 nB) × Fin (2 ^ nB)) :
    p = q ↔ ((splitA nA1 nB p.1).1 = (splitA nA1 nB q.1).1 ∧
      (splitA nA1 nB p.1).2 = (splitA nA1 nB q.1).2 ∧ p.2 = q.2) := by
  constructor
  · intro h; subst h; simp
  · rintro ⟨h1, h2, h3⟩
    apply Prod.ext _ h3
    exact (splitA nA1 nB).injective (Prod.ext h1 h2)

lemma eq_tau_iff (p q : Fin (dimA nA1 nB) × Fin (2 ^ nB)) :
    p = tauF q ↔ ((splitA nA1 nB p.1).1 = (splitA nA1 nB q.1).1 ∧
      (splitA nA1 nB p.1).2 = q.2 ∧ p.2 = (splitA nA1 nB q.1).2) := by
  rw [eq_iff_split]
  unfold tauF
  simp only [Equiv.apply_symm_apply]

lemma povm_eq (x : Fin (2 ^ nA1) × Bool) (p q : Fin (dimA nA1 nB) × Fin (2 ^ nB)) :
    ptmePovm (nA1 := nA1) (nB := nB) x p q =
      chi x.1 p * chi x.1 q * ((if p = q then 1 else 0) +
        (sgn x.2 : ℂ) * (if p = tauF q then 1 else 0)) / 2 := by
  unfold ptmePovm chi
  by_cases h1 : (splitA nA1 nB p.1).1 = x.1
  · by_cases h2 : (splitA nA1 nB q.1).1 = x.1
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, one_mul, one_mul]
      have e1 : ((splitA nA1 nB p.1).2 = (splitA nA1 nB q.1).2 ∧ p.2 = q.2) ↔ p = q := by
        rw [eq_iff_split]; exact ⟨fun h => ⟨h1.trans h2.symm, h⟩, fun h => h.2⟩
      have e2 : ((splitA nA1 nB p.1).2 = q.2 ∧ p.2 = (splitA nA1 nB q.1).2) ↔ p = tauF q := by
        rw [eq_tau_iff]; exact ⟨fun h => ⟨h1.trans h2.symm, h⟩, fun h => h.2⟩
      by_cases h3 : p = q
      · rw [if_pos (e1.mpr h3), if_pos h3]
        by_cases h4 : p = tauF q
        · rw [if_pos (e2.mpr h4), if_pos h4]
        · rw [if_neg (fun h => h4 (e2.mp h)), if_neg h4]
      · rw [if_neg (fun h => h3 (e1.mp h)), if_neg h3]
        by_cases h4 : p = tauF q
        · rw [if_pos (e2.mpr h4), if_pos h4]
        · rw [if_neg (fun h => h4 (e2.mp h)), if_neg h4]
    · rw [if_neg (fun h => h2 h.2), if_neg h2]; simp
  · rw [if_neg (fun h => h1 h.1), if_neg h1]; simp

lemma sgn_sq (r : Bool) : (sgn r : ℂ) * (sgn r : ℂ) = 1 := by
  cases r <;> simp [sgn]

lemma sgn_conj (r : Bool) : star (sgn r : ℂ) = (sgn r : ℂ) := by
  simp [Complex.star_def]

lemma povm_quad_nonneg (x : Fin (2 ^ nA1) × Bool) (z : Fin (dimA nA1 nB) × Fin (2 ^ nB) → ℂ) :
    0 ≤ (∑ p, ∑ q, star (z p) * ptmePovm (nA1 := nA1) (nB := nB) x p q * z q).re := by
  set σ : ℂ := (sgn x.2 : ℂ) with hσ
  set u : Fin (dimA nA1 nB) × Fin (2 ^ nB) → ℂ := fun p => chi x.1 p * z p with hu
  have hchi2 : ∀ p : Fin (dimA nA1 nB) × Fin (2 ^ nB), chi x.1 p * chi x.1 p = chi x.1 p := by
    intro p; unfold chi; split_ifs <;> simp
  have hchir : ∀ p : Fin (dimA nA1 nB) × Fin (2 ^ nB), star (chi x.1 p) = chi x.1 p := by
    intro p; unfold chi; split_ifs <;> simp
  have hinner : ∀ p, ∑ q, star (z p) * ptmePovm (nA1 := nA1) (nB := nB) x p q * z q =
      star (u p) * (u p + σ * u (tauF p)) / 2 := by
    intro p
    simp_rw [povm_eq, ← hσ]
    have : ∀ q, star (z p) * (chi x.1 p * chi x.1 q * ((if p = q then 1 else 0) +
        σ * (if p = tauF q then 1 else 0)) / 2) * z q =
        (star (z p) * chi x.1 p / 2) * ((if p = q then chi x.1 q * z q else 0) +
          σ * (if q = tauF p then chi x.1 q * z q else 0)) := by
      intro q
      have hpq : (p = tauF q) ↔ (q = tauF p) := by
        constructor
        · intro h; rw [h, tauF_tauF]
        · intro h; rw [h, tauF_tauF]
      by_cases h1 : p = q
      · by_cases h2 : q = tauF p
        · rw [if_pos h1, if_pos h1, if_pos (hpq.mpr h2), if_pos h2]; ring
        · rw [if_pos h1, if_pos h1, if_neg (fun h => h2 (hpq.mp h)), if_neg h2]; ring
      · by_cases h2 : q = tauF p
        · rw [if_neg h1, if_neg h1, if_pos (hpq.mpr h2), if_pos h2]; ring
        · rw [if_neg h1, if_neg h1, if_neg (fun h => h2 (hpq.mp h)), if_neg h2]; ring
    simp_rw [this]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, hu, star_mul', hchir, chi_tau]
    have h3 : chi x.1 p * z p = chi x.1 p * (chi x.1 p * z p) := by
      rw [← mul_assoc, hchi2]
    rw [h3]
    ring_nf
  simp_rw [hinner]
  -- symmetrize
  set S : ℂ := ∑ p, star (u p) * (u p + σ * u (tauF p)) with hS
  have hS' : S = ∑ p, star (u (tauF p)) * (u (tauF p) + σ * u p) := by
    rw [hS]
    have := Equiv.sum_comp (tau (nA1 := nA1) (nB := nB))
      (fun p => star (u p) * (u p + σ * u (tauF p)))
    rw [← this]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    show star (u (tauF p)) * (u (tauF p) + σ * u (tauF (tauF p))) = _
    rw [tauF_tauF]
  have h2S : 2 * S = ∑ p, star (u p + σ * u (tauF p)) * (u p + σ * u (tauF p)) := by
    have : 2 * S = S + S := by ring
    rw [this]
    nth_rewrite 2 [hS']
    rw [hS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hsq := sgn_sq x.2
    simp only [hu, hσ, star_add, star_mul', sgn_conj]
    linear_combination (-(star (chi x.1 (tauF p)) * star (z (tauF p)) *
      (chi x.1 (tauF p) * z (tauF p)))) * hsq
  have hnn : 0 ≤ ∑ p, star (u p + σ * u (tauF p)) * (u p + σ * u (tauF p)) :=
    Finset.sum_nonneg (fun p _ => star_mul_self_nonneg _)
  have hS0 : 0 ≤ S := by
    have : S = (2 * S) / 2 := by ring
    rw [this, h2S]
    exact div_nonneg hnn (by norm_num)
  have hsum : ∑ p, star (u p) * (u p + σ * u (tauF p)) / 2 = S / 2 := by
    rw [hS, Finset.sum_div]
  rw [hsum]
  have := div_nonneg hS0 (show (0:ℂ) ≤ 2 by norm_num)
  exact (Complex.le_def.mp this).1

end PTAux
namespace PTAux

variable {nA1 nB : ℕ}

/-- A PSD factorization `A = Bᴴ B`. -/
lemma psd_factor {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    ∃ B : Matrix ι ι ℂ, A = Bᴴ * B := by
  set U : Matrix ι ι ℂ := (hA.1.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  refine ⟨Matrix.diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ)) * star U, ?_⟩
  conv_lhs => rw [hA.1.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [show (Matrix.diagonal (star fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ))) =
      Matrix.diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ)) by
    congr 1; funext i; simp]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  congr 3
  funext i
  simp only [Function.comp_apply]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  rfl


/-- The dilated unitary `U ⊗ I_B`. -/
def Wd (V : U (dimA nA1 nB)) : OpAB nA1 nB :=
  Matrix.kroneckerMap (· * ·) (V : Matrix (Fin (dimA nA1 nB)) (Fin (dimA nA1 nB)) ℂ)
    (1 : Matrix (Fin (2 ^ nB)) (Fin (2 ^ nB)) ℂ)

lemma ptmeProb_eq (ρ : OpAB nA1 nB) (V : U (dimA nA1 nB)) (x : Fin (2 ^ nA1) × Bool) :
    ptmeProb ρ V x = (Wd V * ρ * star (Wd V) * ptmePovm x).trace.re := rfl

lemma Wd_star_mul (V : U (dimA nA1 nB)) : star (Wd V) * Wd V = 1 := by
  unfold Wd
  have hV : star (V : Matrix (Fin (dimA nA1 nB)) (Fin (dimA nA1 nB)) ℂ) *
      (V : Matrix (Fin (dimA nA1 nB)) (Fin (dimA nA1 nB)) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.2
  rw [Matrix.star_eq_conjTranspose]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose,
    hV, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]

lemma ptmeProb_nonneg (ρ : OpAB nA1 nB) (hρ : IsDensity ρ) (V : U (dimA nA1 nB))
    (x : Fin (2 ^ nA1) × Bool) : 0 ≤ ptmeProb ρ V x := by
  obtain ⟨B, hB⟩ := psd_factor ρ hρ.1
  rw [ptmeProb_eq]
  set C : OpAB nA1 nB := B * star (Wd V) with hC
  have hY : Wd V * ρ * star (Wd V) = Cᴴ * C := by
    rw [hB, hC, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hY, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Complex.re_sum]
  refine Finset.sum_nonneg (fun i _ => ?_)
  have h := povm_quad_nonneg (nA1 := nA1) (nB := nB) x (fun q => star (C i q))
  have heq : ∑ q, (∑ p, C i p * ptmePovm x p q) * star (C i q) =
      ∑ p, ∑ q, star (star (C i p)) * ptmePovm x p q * star (C i q) := by
    simp only [star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [heq]
  exact h

lemma povm_sum (p q : Fin (dimA nA1 nB) × Fin (2 ^ nB)) :
    ∑ x : Fin (2 ^ nA1) × Bool, ptmePovm (nA1 := nA1) (nB := nB) x p q =
      if p = q then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [povm_eq, Fintype.sum_bool]
  have hs : ∀ b : Fin (2 ^ nA1), chi b p * chi b q * ((if p = q then 1 else 0) +
        (sgn true : ℂ) * (if p = tauF q then 1 else 0)) / 2 +
      chi b p * chi b q * ((if p = q then 1 else 0) +
        (sgn false : ℂ) * (if p = tauF q then 1 else 0)) / 2 =
      chi b p * chi b q * (if p = q then 1 else 0) := by
    intro b; simp only [sgn, if_true, Bool.false_eq_true, if_false]; push_cast
    split_ifs <;> ring
  simp_rw [hs]
  by_cases h : p = q
  · subst h
    simp only [if_true, mul_one]
    unfold chi
    simp
  · simp [h]

lemma sum_ptmeProb (ρ : OpAB nA1 nB) (hρ : IsDensity ρ) (V : U (dimA nA1 nB)) :
    ∑ x : Fin (2 ^ nA1) × Bool, ptmeProb ρ V x = 1 := by
  simp_rw [ptmeProb_eq]
  rw [← Complex.re_sum]
  have h1 : ∑ x : Fin (2 ^ nA1) × Bool, (Wd V * ρ * star (Wd V) * ptmePovm x).trace =
      (Wd V * ρ * star (Wd V) * ∑ x : Fin (2 ^ nA1) × Bool, ptmePovm (nA1 := nA1) (nB := nB) x).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
  have h2 : ∑ x : Fin (2 ^ nA1) × Bool, ptmePovm (nA1 := nA1) (nB := nB) x = 1 := by
    ext p q
    rw [Matrix.sum_apply, povm_sum, Matrix.one_apply]
  rw [h1, h2, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Wd_star_mul,
    Matrix.one_mul, hρ.2]
  simp

lemma continuous_ptmeProb (ρ : OpAB nA1 nB) (x : Fin (2 ^ nA1) × Bool) :
    Continuous (fun V : U (dimA nA1 nB) => ptmeProb ρ V x) := by
  have hW : Continuous (fun V : U (dimA nA1 nB) => Wd V) := by
    unfold Wd
    refine continuous_matrix fun p q => ?_
    simp only [Matrix.kroneckerMap_apply]
    exact (continuous_subtype_val.matrix_elem _ _).mul continuous_const
  simp_rw [ptmeProb_eq]
  exact Complex.continuous_re.comp
    ((((hW.matrix_mul continuous_const).matrix_mul hW.star).matrix_mul
      continuous_const).matrix_trace)

end PTAux
namespace GenAux

instance compact_unitary (ι : Type) [Fintype ι] [DecidableEq ι] :
    CompactSpace (Matrix.unitaryGroup ι ℂ) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hK : IsCompact (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : ι => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hC : IsClosed ((Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))) := by
    have : ((Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))) = {A | star A * A = 1} := by
      ext A; exact Matrix.mem_unitaryGroup_iff'
    rw [this]
    exact isClosed_eq (continuous_star.matrix_mul continuous_id) continuous_const
  refine hK.of_isClosed_subset hC ?_
  intro U hU i _ j _
  simpa using entry_norm_bound_of_unitary hU i j

instance secondCountable_unitary (ι : Type) [Fintype ι] [DecidableEq ι] :
    SecondCountableTopology (Matrix.unitaryGroup ι ℂ) := by
  haveI : SecondCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _


variable {m : ℕ} {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

lemma expect_setting_gen (ν : Measure (U m)) [IsFiniteMeasure ν] (P : U m → X → ℝ)
    (hP0 : ∀ V x, 0 ≤ P V x) (hPc : ∀ x, Continuous (fun V => P V x)) {NM : ℕ}
    (f : (Fin NM → X) → ℝ) :
    expect (settingLaw ν P NM) (fun x => f x.2) =
      ∫ V, ∑ b : Fin NM → X, (∏ i, P V (b i)) * f b ∂ν := by
  have hcontP : ∀ b : Fin NM → X, Continuous (fun V : U m => ∏ i, P V (b i)) :=
    fun b => continuous_finset_prod _ fun i _ => hPc (b i)
  have hintP : ∀ b : Fin NM → X, Integrable (fun V : U m => ∏ i, P V (b i)) ν :=
    fun b => (hcontP b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn : ∀ (b : Fin NM → X) (V : U m), 0 ≤ ∏ i, P V (b i) :=
    fun b V => Finset.prod_nonneg fun i _ => hP0 V (b i)
  haveI : ∀ b : Fin NM → X,
      IsFiniteMeasure (ν.withDensity fun V => ENNReal.ofReal (∏ i, P V (b i))) :=
    fun b => isFiniteMeasure_withDensity_ofReal (hintP b).2
  have hmeas : Measurable (fun x : U m × (Fin NM → X) => f x.2) :=
    (measurable_of_finite f).comp measurable_snd
  unfold expect settingLaw
  rw [integral_finsetSum_measure]
  · rw [integral_finset_sum _ (fun b _ => (hintP b).mul_const _)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_map (show Measurable (fun V : U m => (V, b)) from
      measurable_id.prodMk measurable_const).aemeasurable hmeas.aestronglyMeasurable]
    dsimp only
    rw [integral_const, integral_mul_const, smul_eq_mul]
    congr 1
    rw [Measure.real, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hintP b) (Filter.Eventually.of_forall (hnn b)),
      ENNReal.toReal_ofReal (integral_nonneg (hnn b))]
  · intro b _
    refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ c, |f c|)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun c => |f c|) (fun c _ => abs_nonneg _) (Finset.mem_univ x.2)

/-- Marginal law of the outcomes of one setting. -/
noncomputable def qw (ν : Measure (U m)) (P : U m → X → ℝ) {NM : ℕ} (b : Fin NM → X) : ℝ :=
  ∫ V, ∏ i, P V (b i) ∂ν

lemma qw_nonneg (ν : Measure (U m)) (P : U m → X → ℝ) (hP0 : ∀ V x, 0 ≤ P V x) {NM : ℕ}
    (b : Fin NM → X) : 0 ≤ qw ν P b :=
  integral_nonneg fun V => Finset.prod_nonneg fun i _ => hP0 V (b i)

lemma sum_qw (ν : Measure (U m)) [IsProbabilityMeasure ν] (P : U m → X → ℝ)
    (hPc : ∀ x, Continuous (fun V => P V x)) (hP1 : ∀ V, ∑ x, P V x = 1) {NM : ℕ} :
    ∑ b : Fin NM → X, qw ν P b = 1 := by
  unfold qw
  rw [← integral_finset_sum _ (fun b _ => (continuous_finset_prod _ fun i _ =>
    hPc (b i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have : ∀ V : U m, ∑ b : Fin NM → X, ∏ i, P V (b i) = 1 := by
    intro V
    rw [← Fintype.prod_sum (fun (_ : Fin NM) (y : X) => P V y), hP1 V]
    simp
  simp_rw [this]
  simp

lemma expect_snd_eq (ν : Measure (U m)) [IsProbabilityMeasure ν] (P : U m → X → ℝ)
    (hP0 : ∀ V x, 0 ≤ P V x) (hPc : ∀ x, Continuous (fun V => P V x)) {NM : ℕ}
    (f : (Fin NM → X) → ℝ) :
    expect (settingLaw ν P NM) (fun x => f x.2) = ∑ b, qw ν P b * f b := by
  rw [expect_setting_gen ν P hP0 hPc f]
  rw [integral_finset_sum _ (fun b _ => ((continuous_finset_prod _ fun i _ =>
    hPc (b i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [integral_mul_const]
  rfl

lemma var_snd_eq (ν : Measure (U m)) [IsProbabilityMeasure ν] (P : U m → X → ℝ)
    (hP0 : ∀ V x, 0 ≤ P V x) (hPc : ∀ x, Continuous (fun V => P V x)) {NM : ℕ}
    (f : (Fin NM → X) → ℝ) :
    var (settingLaw ν P NM) (fun x => f x.2) =
      ∑ b, qw ν P b * (f b - expect (settingLaw ν P NM) (fun x => f x.2)) ^ 2 := by
  unfold var
  exact expect_snd_eq ν P hP0 hPc (fun b => (f b - expect (settingLaw ν P NM) (fun x => f x.2)) ^ 2)

open Classical in
lemma experimentLaw_snd (ν : Measure (U m)) [IsProbabilityMeasure ν] (P : U m → X → ℝ)
    (hP0 : ∀ V x, 0 ≤ P V x) (hPc : ∀ x, Continuous (fun V => P V x)) {NU NM : ℕ}
    (B : Set (Fin NU → Fin NM → X)) :
    experimentLaw ν P NU NM {ω | ω.2 ∈ B} =
      ∑ bs : Fin NU → Fin NM → X,
        (if bs ∈ B then ENNReal.ofReal (∏ s, qw ν P (bs s)) else 0) := by
  classical
  unfold experimentLaw
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun bs _ => ?_)
  have hB : MeasurableSet {ω : (Fin NU → U m) × (Fin NU → Fin NM → X) | ω.2 ∈ B} :=
    measurable_snd (Set.toFinite B).measurableSet
  rw [Measure.map_apply (show Measurable (fun Vs : Fin NU → U m => (Vs, bs)) from
    measurable_id.prodMk measurable_const) hB]
  by_cases h : bs ∈ B
  · have hpre : (fun Vs : Fin NU → U m => (Vs, bs)) ⁻¹'
        {ω : (Fin NU → U m) × (Fin NU → Fin NM → X) | ω.2 ∈ B} = Set.univ := by
      ext Vs; simp [h]
    rw [hpre, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, if_pos h]
    have hcont : Continuous (fun Vs : Fin NU → U m => ∏ s, ∏ i, P (Vs s) (bs s i)) :=
      continuous_finset_prod _ fun s _ => continuous_finset_prod _ fun i _ =>
        (hPc (bs s i)).comp (continuous_apply s)
    have hint : Integrable (fun Vs : Fin NU → U m => ∏ s, ∏ i, P (Vs s) (bs s i))
        (Measure.pi fun _ : Fin NU => ν) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hnn : 0 ≤ᵐ[Measure.pi fun _ : Fin NU => ν]
        (fun Vs : Fin NU → U m => ∏ s, ∏ i, P (Vs s) (bs s i)) :=
      Filter.Eventually.of_forall fun Vs => Finset.prod_nonneg fun s _ =>
        Finset.prod_nonneg fun i _ => hP0 (Vs s) (bs s i)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    exact integral_fintype_prod_eq_prod (fun s (V : U m) => ∏ i, P V (bs s i))
  · have hpre : (fun Vs : Fin NU → U m => (Vs, bs)) ⁻¹'
        {ω : (Fin NU → U m) × (Fin NU → Fin NM → X) | ω.2 ∈ B} = ∅ := by
      ext Vs; simp [h]
    rw [hpre, measure_empty, if_neg h]

end GenAux
namespace GenAux

open scoped Matrix.Norms.L2Operator in
lemma integral_tensorMoment_entry {d : ℕ} (ν : Measure (U d)) [IsFiniteMeasure ν] (t : ℕ)
    (p q : MIdx d t) :
    ∫ V, tensorMoment t (V : Matrix (Fin d) (Fin d) ℂ) p q ∂ν = momentOp ν t p q := by
  have hcont : Continuous (fun V : U d => tensorMoment t (V : Matrix (Fin d) (Fin d) ℂ)) := by
    unfold tensorMoment
    refine continuous_matrix fun p q => ?_
    refine Continuous.mul (continuous_finset_prod _ fun a _ => ?_)
      (continuous_finset_prod _ fun b _ => ?_)
    · exact continuous_subtype_val.matrix_elem _ _
    · exact (continuous_subtype_val.matrix_elem _ _).star
  have hint : Integrable (fun V : U d => tensorMoment t (V : Matrix (Fin d) (Fin d) ℂ)) ν :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : Matrix (MIdx d t) (MIdx d t) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ p q)
  have := ContinuousLinearMap.integral_comp_comm L hint
  simpa [L, momentOp] using this

lemma tensorMoment_snoc_sum {d m : ℕ} (V : U d) (x0 : Fin d) (p q : MIdx d m) :
    tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) p q =
      ∑ j : Fin d, tensorMoment (m + 1) (V : Matrix (Fin d) (Fin d) ℂ)
        (Fin.snoc p.1 x0, Fin.snoc p.2 x0) (Fin.snoc q.1 j, Fin.snoc q.2 j) := by
  have hrow : ∑ j : Fin d, (V : Matrix (Fin d) (Fin d) ℂ) x0 j *
      star ((V : Matrix (Fin d) (Fin d) ℂ) x0 j) = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp V.2
    have := congrFun (congrFun h x0) x0
    simpa [Matrix.mul_apply, Matrix.star_apply] using this
  unfold tensorMoment
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have : ∀ j : Fin d, (∏ a : Fin m, (V : Matrix (Fin d) (Fin d) ℂ) (p.1 a) (q.1 a)) *
        (V : Matrix (Fin d) (Fin d) ℂ) x0 j *
      ((∏ b : Fin m, star ((V : Matrix (Fin d) (Fin d) ℂ) (p.2 b) (q.2 b))) *
        star ((V : Matrix (Fin d) (Fin d) ℂ) x0 j)) =
      ((∏ a : Fin m, (V : Matrix (Fin d) (Fin d) ℂ) (p.1 a) (q.1 a)) *
        (∏ b : Fin m, star ((V : Matrix (Fin d) (Fin d) ℂ) (p.2 b) (q.2 b)))) *
        ((V : Matrix (Fin d) (Fin d) ℂ) x0 j * star ((V : Matrix (Fin d) (Fin d) ℂ) x0 j)) := by
    intro j; ring
  simp_rw [this]
  rw [← Finset.mul_sum, hrow, mul_one]

lemma continuous_tensorMoment_entry {d m : ℕ} (p q : MIdx d m) :
    Continuous (fun V : U d => tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) p q) := by
  unfold tensorMoment
  refine Continuous.mul (continuous_finset_prod _ fun a _ => ?_)
    (continuous_finset_prod _ fun b _ => ?_)
  · exact continuous_subtype_val.matrix_elem _ _
  · exact (continuous_subtype_val.matrix_elem _ _).star

lemma design_succ {d : ℕ} (hd : 0 < d) (μ ν : Measure (U d)) [IsProbabilityMeasure μ] (m : ℕ)
    (h : IsExactDesign μ ν (m + 1)) : IsExactDesign μ ν m := by
  refine ⟨h.1, ?_⟩
  haveI := h.1
  set x0 : Fin d := ⟨0, hd⟩
  funext p q
  rw [← integral_tensorMoment_entry ν m p q, ← integral_tensorMoment_entry μ m p q]
  simp_rw [tensorMoment_snoc_sum _ x0 p q]
  rw [integral_finset_sum _ (fun j _ => (continuous_tensorMoment_entry _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),
    integral_finset_sum _ (fun j _ => (continuous_tensorMoment_entry _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_tensorMoment_entry, integral_tensorMoment_entry, h.2]

lemma design_le {d : ℕ} (hd : 0 < d) (μ ν : Measure (U d)) [IsProbabilityMeasure μ] (k m : ℕ)
    (hkm : k ≤ m) (h : IsExactDesign μ ν m) : IsExactDesign μ ν k := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; exact h
  | succ m ih =>
    rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · exact ih (by omega) (design_succ hd μ ν m h)
    · have : k = m + 1 := by omega
      subst this; exact h

lemma second_moment {X : Type} [Fintype X] {NU : ℕ} (q g : X → ℝ) (hq1 : ∑ b, q b = 1)
    (hg0 : ∑ b, q b * g b = 0) :
    ∑ bs : Fin NU → X, (∏ s, q (bs s)) * (∑ s, g (bs s)) ^ 2 = NU * ∑ b, q b * g b ^ 2 := by
  classical
  have key : ∀ s s' : Fin NU, ∑ bs : Fin NU → X, (∏ r, q (bs r)) * (g (bs s) * g (bs s')) =
      if s = s' then ∑ b, q b * g b ^ 2 else 0 := by
    intro s s'
    have h1 : ∀ bs : Fin NU → X, (∏ r, q (bs r)) * (g (bs s) * g (bs s')) =
        ∏ r, (q (bs r) * ((if r = s then g (bs r) else 1) * (if r = s' then g (bs r) else 1))) := by
      intro bs
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_ite_eq' Finset.univ s (fun r => g (bs r)),
        Finset.prod_ite_eq' Finset.univ s' (fun r => g (bs r))]
      simp
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun r b => q b * ((if r = s then g b else 1) * (if r = s' then g b else 1)))]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    have hrest : ∀ r ∈ Finset.univ.erase s,
        ∑ b, q b * ((if r = s then g b else 1) * (if r = s' then g b else 1)) =
          if r = s' then 0 else 1 := by
      intro r hr
      have hrs : r ≠ s := Finset.ne_of_mem_erase hr
      by_cases hrs' : r = s'
      · subst hrs'
        simp [hrs, hg0]
      · simp [hrs, hrs', hq1]
    rw [Finset.prod_congr rfl hrest]
    by_cases hss : s = s'
    · subst hss
      have hrest' : ∏ r ∈ Finset.univ.erase s, (if r = s then (0:ℝ) else 1) = 1 :=
        Finset.prod_eq_one (fun r hr => by rw [if_neg (Finset.ne_of_mem_erase hr)])
      rw [hrest', mul_one, if_pos rfl]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      simp [sq]
    · rw [if_neg hss]
      have h0 : ∑ b, q b * ((if s = s then g b else 1) * (if s = s' then g b else 1)) = 0 := by
        simp [hss, hg0]
      rw [h0, zero_mul]
  have hexp : ∀ bs : Fin NU → X, (∏ s, q (bs s)) * (∑ s, g (bs s)) ^ 2 =
      ∑ s, ∑ s', (∏ r, q (bs r)) * (g (bs s) * g (bs s')) := by
    intro bs
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.mul_sum]
  calc ∑ bs : Fin NU → X, (∏ s, q (bs s)) * (∑ s, g (bs s)) ^ 2
      = ∑ bs : Fin NU → X, ∑ s, ∑ s', (∏ r, q (bs r)) * (g (bs s) * g (bs s')) :=
        Finset.sum_congr rfl (fun bs _ => hexp bs)
    _ = ∑ s : Fin NU, ∑ s' : Fin NU, ∑ bs : Fin NU → X,
          (∏ r, q (bs r)) * (g (bs s) * g (bs s')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ s : Fin NU, ∑ s' : Fin NU, (if s = s' then ∑ b, q b * g b ^ 2 else 0) := by
        simp_rw [key]
    _ = NU * ∑ b, q b * g b ^ 2 := by
        simp [Finset.sum_ite_eq]

lemma chebyshev_discrete {X : Type} [Fintype X] {NU : ℕ} (hNU : 0 < NU) (q f : X → ℝ)
    (hq0 : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) (m : ℝ) (hm : ∑ b, q b * f b = m) (η : ℝ)
    (hη : 0 < η) :
    ∑ bs : Fin NU → X, (if η < |(NU : ℝ)⁻¹ * ∑ s, f (bs s) - m| then ∏ s, q (bs s) else 0) ≤
      (∑ b, q b * (f b - m) ^ 2) / (NU * η ^ 2) := by
  classical
  have hg0 : ∑ b, q b * (f b - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hm, ← Finset.sum_mul, hq1, one_mul, sub_self]
  have h2 := second_moment (NU := NU) q (fun b => f b - m) hq1 hg0
  have hNUr : (0:ℝ) < NU := by exact_mod_cast hNU
  have hpt : ∀ bs : Fin NU → X,
      (if η < |(NU : ℝ)⁻¹ * ∑ s, f (bs s) - m| then ∏ s, q (bs s) else 0) ≤
        (∏ s, q (bs s)) * (∑ s, (f (bs s) - m)) ^ 2 / ((NU : ℝ) ^ 2 * η ^ 2) := by
    intro bs
    have hw : 0 ≤ ∏ s, q (bs s) := Finset.prod_nonneg fun s _ => hq0 _
    split_ifs with h
    · have heq : (NU : ℝ)⁻¹ * ∑ s, f (bs s) - m = (NU : ℝ)⁻¹ * ∑ s, (f (bs s) - m) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
      rw [heq, abs_mul, abs_inv, abs_of_pos hNUr] at h
      have h3 : η * NU < |∑ s, (f (bs s) - m)| := by
        have := mul_lt_mul_of_pos_left h hNUr
        rw [← mul_assoc, mul_inv_cancel₀ hNUr.ne', one_mul] at this
        linarith
      have h4 : (η * NU) ^ 2 ≤ (∑ s, (f (bs s) - m)) ^ 2 := by
        rw [← sq_abs (∑ s, (f (bs s) - m))]
        exact pow_le_pow_left₀ (by positivity) h3.le 2
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hw, h4]
    · exact div_nonneg (mul_nonneg hw (sq_nonneg _)) (by positivity)
  calc _ ≤ ∑ bs : Fin NU → X,
        (∏ s, q (bs s)) * (∑ s, (f (bs s) - m)) ^ 2 / ((NU : ℝ) ^ 2 * η ^ 2) :=
        Finset.sum_le_sum (fun bs _ => hpt bs)
    _ = (NU * ∑ b, q b * (f b - m) ^ 2) / ((NU : ℝ) ^ 2 * η ^ 2) := by
        rw [← Finset.sum_div, h2]
    _ = _ := by field_simp


end GenAux
namespace GenAux

lemma param_bound_pt (t k : ℕ) (ht : 2 ≤ t) (hk1 : 1 ≤ k) (hkt : k ≤ t)
    (A dA1 dB ε K c₂ c₃ : ℝ) (NU NM : ℕ) (hA : A = dA1 * dB) (hdA1 : 1 ≤ dA1) (hdB : 1 ≤ dB)
    (hε0 : 0 < ε) (hK : 0 < K) (hc₂ : K ≤ c₂) (hc₃ : K ≤ c₃) (hc₃1 : 1 ≤ c₃)
    (hNU1 : 1 ≤ (NU : ℝ)) (hNUc : c₂ * (dB / (A * ε ^ 2)) ≤ NU)
    (hNM : c₃ * A * dB * min ((dB / (A * ε ^ 2)) ^ (1 / (t : ℝ))) 1 ≤ NM) :
    K * max (1 / dA1) ((A * dB) ^ k / (dA1 * (NM : ℝ) ^ k)) ≤ NU * ε ^ 2 := by
  have hdA1pos : 0 < dA1 := by linarith
  have hdBpos : 0 < dB := by linarith
  have hApos : 0 < A := by rw [hA]; positivity
  have hε2 : 0 < ε ^ 2 := by positivity
  have htpos : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  set Ξ := dB / (A * ε ^ 2) with hΞ
  have hΞpos : 0 < Ξ := by positivity
  have hinvdA1 : 1 / dA1 = Ξ * ε ^ 2 := by
    rw [hΞ, hA]; field_simp
  have ha : K * (1 / dA1) ≤ NU * ε ^ 2 := by
    rw [hinvdA1]
    have h1 : K * Ξ ≤ NU := le_trans (mul_le_mul_of_nonneg_right hc₂ hΞpos.le) hNUc
    nlinarith
  rw [mul_max_of_nonneg _ _ hK.le]
  refine max_le ha ?_
  set m := min (Ξ ^ (1 / (t : ℝ))) 1 with hm
  have hmpos : 0 < m := lt_min (Real.rpow_pos_of_pos hΞpos _) one_pos
  have hNMpos : 0 < (NM : ℝ) := lt_of_lt_of_le (by positivity) hNM
  have hpow : c₃ * ((A * dB) ^ k * m ^ k) ≤ (NM : ℝ) ^ k := by
    have h1 : (c₃ * A * dB * m) ^ k ≤ (NM : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) hNM k
    have h2 : c₃ ≤ c₃ ^ k := le_self_pow₀ hc₃1 (by omega)
    calc c₃ * ((A * dB) ^ k * m ^ k) ≤ c₃ ^ k * ((A * dB) ^ k * m ^ k) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (c₃ * A * dB * m) ^ k := by ring
      _ ≤ _ := h1
  have hb1 : (A * dB) ^ k / (dA1 * (NM : ℝ) ^ k) ≤ 1 / (c₃ * dA1 * m ^ k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hpow]
  calc K * ((A * dB) ^ k / (dA1 * (NM : ℝ) ^ k)) ≤ K * (1 / (c₃ * dA1 * m ^ k)) :=
        mul_le_mul_of_nonneg_left hb1 hK.le
    _ ≤ NU * ε ^ 2 := by
      rcases le_total 1 Ξ with hΞ1 | hΞ1
      · have hm1 : m = 1 := by
          rw [hm]; apply min_eq_right
          exact Real.one_le_rpow hΞ1 (by positivity)
        rw [hm1, one_pow, mul_one]
        calc K * (1 / (c₃ * dA1)) ≤ K * (1 / dA1) := by
              apply mul_le_mul_of_nonneg_left _ hK.le
              apply one_div_le_one_div_of_le hdA1pos; nlinarith
          _ ≤ _ := ha
      · have hm1 : m = Ξ ^ (1 / (t : ℝ)) := by
          rw [hm]; apply min_eq_left
          exact Real.rpow_le_one hΞpos.le hΞ1 (by positivity)
        have hmk : m ^ k = Ξ ^ ((k : ℝ) / t) := by
          rw [hm1, ← Real.rpow_natCast, ← Real.rpow_mul hΞpos.le]
          congr 1; field_simp
        have hΞk : Ξ ≤ Ξ ^ ((k : ℝ) / t) := by
          calc Ξ = Ξ ^ (1 : ℝ) := (Real.rpow_one Ξ).symm
            _ ≤ Ξ ^ ((k : ℝ) / t) :=
                Real.rpow_le_rpow_of_exponent_ge hΞpos hΞ1
                  (by rw [div_le_one htpos]; exact_mod_cast hkt)
        rw [hmk]
        have hKc : K / c₃ ≤ 1 := by rw [div_le_one (by linarith)]; exact hc₃
        calc K * (1 / (c₃ * dA1 * Ξ ^ ((k : ℝ) / t))) ≤ K * (1 / (c₃ * dA1 * Ξ)) := by
              apply mul_le_mul_of_nonneg_left _ hK.le
              apply one_div_le_one_div_of_le (by positivity)
              exact mul_le_mul_of_nonneg_left hΞk (by positivity)
          _ = (K / c₃) * ε ^ 2 := by
              rw [hΞ, hA]; field_simp
          _ ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right hKc hε2.le
          _ ≤ NU * ε ^ 2 := by nlinarith

end GenAux

theorem solution (t : ℕ) (ht : 2 ≤ t) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ (nA1 nB : ℕ) (ρ : OpAB nA1 nB) (ε : ℝ) (μH ν : Measure (U (dimA nA1 nB)))
        [IsProbabilityMeasure ν] (NU NM : ℕ),
        IsDensity ρ → 0 < ε → ε < 1 → c₁ ≤ (dimA nA1 nB : ℝ) * ε →
        IsHaarProb μH → IsExactDesign μH ν (2 * t) →
        let Ξ₂ : ℝ := (2 ^ nB : ℝ) / ((dimA nA1 nB : ℝ) * ε ^ 2)
        NU = ⌈max 1 (c₂ * Ξ₂)⌉₊ →
        c₃ * (dimA nA1 nB : ℝ) * (2 ^ nB : ℝ) * min (Ξ₂ ^ (1 / (t : ℝ))) 1 ≤ (NM : ℝ) →
        ENNReal.ofReal (1 - δ) ≤
          ptmeLaw ν ρ NU NM {ω | ∀ k ∈ Finset.Icc 2 t, |pPTHat ω k - ptMoment ρ k| ≤ ε} := by
  obtain ⟨C20, hC20, hS20⟩ := QNonlinSingle.lemma_S20 t ht 1 one_pos
  choose! C17 hC17pos hC17 using (fun k (hk : 2 ≤ k) => QNonlinSingle.lemma_S17 k hk)
  choose! C18 hC18pos hC18 using (fun k (hk : 2 ≤ k) => QNonlinSingle.lemma_S18 k hk)
  set C17m : ℝ := ∑ k ∈ Finset.Icc 2 t, C17 k with hC17m
  set C18m : ℝ := ∑ k ∈ Finset.Icc 2 t, C18 k with hC18m
  have hC17ge : ∀ k ∈ Finset.Icc 2 t, C17 k ≤ C17m := fun k hk =>
    Finset.single_le_sum (f := C17) (fun j hj => (hC17pos j (Finset.mem_Icc.mp hj).1).le) hk
  have hC18ge : ∀ k ∈ Finset.Icc 2 t, C18 k ≤ C18m := fun k hk =>
    Finset.single_le_sum (f := C18) (fun j hj => (hC18pos j (Finset.mem_Icc.mp hj).1).le) hk
  have hmem2 : 2 ∈ Finset.Icc 2 t := Finset.mem_Icc.mpr ⟨le_rfl, ht⟩
  have hC17mpos : 0 < C17m := lt_of_lt_of_le (hC17pos 2 le_rfl) (hC17ge 2 hmem2)
  have hC18mpos : 0 < C18m := lt_of_lt_of_le (hC18pos 2 le_rfl) (hC18ge 2 hmem2)
  set M : ℝ := max 1 C20 with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have htpos : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  set K : ℝ := 4 * C18m * M ^ 2 * t / δ with hK
  have hKpos : 0 < K := by positivity
  refine ⟨2 * M * C17m, K + 1, max (t : ℝ) (K + 1), by positivity, by positivity,
    by positivity, ?_⟩
  intro nA1 nB ρ ε μH ν _ NU NM hρ hε0 hε1 hc₁ hH hν Ξ₂ hNU hNM
  have hdA1 : (1 : ℝ) ≤ (2 ^ nA1 : ℝ) := one_le_pow₀ (by norm_num)
  have hdB : (1 : ℝ) ≤ (2 ^ nB : ℝ) := one_le_pow₀ (by norm_num)
  have hAeq : (dimA nA1 nB : ℝ) = (2 ^ nA1 : ℝ) * (2 ^ nB : ℝ) := by
    simp [dimA]
  have hApos : (0 : ℝ) < (dimA nA1 nB : ℝ) := by rw [hAeq]; positivity
  have hdpos : 0 < dimA nA1 nB := by exact_mod_cast hApos
  haveI := hH.1
  have hΞpos : 0 < Ξ₂ := by positivity
  have hNU1 : 1 ≤ (NU : ℝ) := by
    rw [hNU]; exact le_trans (le_max_left _ _) (Nat.le_ceil _)
  have hNUc : (K + 1) * Ξ₂ ≤ NU := by
    rw [hNU]; exact le_trans (le_max_right _ _) (Nat.le_ceil _)
  have hNUpos : 0 < NU := by exact_mod_cast (lt_of_lt_of_le one_pos hNU1)
  have hAB1 : 1 ≤ (dimA nA1 nB : ℝ) * (2 ^ nB : ℝ) * min (Ξ₂ ^ (1 / (t : ℝ))) 1 := by
    rcases le_total 1 Ξ₂ with h1 | h1
    · rw [min_eq_right (Real.one_le_rpow h1 (by positivity)), mul_one, hAeq]
      nlinarith
    · have hle : Ξ₂ ≤ Ξ₂ ^ (1 / (t : ℝ)) := by
        calc Ξ₂ = Ξ₂ ^ (1 : ℝ) := (Real.rpow_one Ξ₂).symm
          _ ≤ Ξ₂ ^ (1 / (t : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hΞpos h1
              (by rw [div_le_one htpos]; exact_mod_cast (show 1 ≤ t by omega))
      rw [min_eq_left (Real.rpow_le_one hΞpos.le h1 (by positivity))]
      have h2 : (dimA nA1 nB : ℝ) * (2 ^ nB : ℝ) * Ξ₂ = (2 ^ nB : ℝ) ^ 2 / ε ^ 2 := by
        simp only [Ξ₂]; field_simp
      have h3 : 1 ≤ (2 ^ nB : ℝ) ^ 2 / ε ^ 2 := by
        rw [le_div_iff₀ (by positivity), one_mul]
        have : ε ^ 2 ≤ 1 := by nlinarith
        nlinarith
      calc (1 : ℝ) ≤ (2 ^ nB : ℝ) ^ 2 / ε ^ 2 := h3
        _ = (dimA nA1 nB : ℝ) * (2 ^ nB : ℝ) * Ξ₂ := h2.symm
        _ ≤ (dimA nA1 nB : ℝ) * (2 ^ nB : ℝ) * Ξ₂ ^ (1 / (t : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
  have hNMt : (t : ℝ) ≤ NM := by
    calc (t : ℝ) ≤ max (t : ℝ) (K + 1) * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ max (t : ℝ) (K + 1) * ((dimA nA1 nB : ℝ) * (2 ^ nB : ℝ) * min (Ξ₂ ^ (1 / (t : ℝ))) 1) :=
          mul_le_mul_of_nonneg_left hAB1 (by positivity)
      _ = max (t : ℝ) (K + 1) * (dimA nA1 nB : ℝ) * (2 ^ nB : ℝ) * min (Ξ₂ ^ (1 / (t : ℝ))) 1 := by
          ring
      _ ≤ NM := hNM
  have hP0 : ∀ V x, 0 ≤ ptmeProb ρ V x := fun V x => PTAux.ptmeProb_nonneg ρ hρ V x
  have hPc : ∀ x, Continuous (fun V => ptmeProb ρ V x) := fun x => PTAux.continuous_ptmeProb ρ x
  have hP1 : ∀ V, ∑ x, ptmeProb ρ V x = 1 := fun V => PTAux.sum_ptmeProb ρ hρ V
  have hq0 : ∀ b : Fin NM → Fin (2 ^ nA1) × Bool, 0 ≤ GenAux.qw ν (ptmeProb ρ) b :=
    GenAux.qw_nonneg ν (ptmeProb ρ) hP0
  have hq1 : ∑ b : Fin NM → Fin (2 ^ nA1) × Bool, GenAux.qw ν (ptmeProb ρ) b = 1 :=
    GenAux.sum_qw ν (ptmeProb ρ) hPc hP1
  set η : ℝ := ε / M with hη
  have hηpos : 0 < η := by positivity
  have hη1 : η < 1 := by rw [hη, div_lt_one (by linarith)]; linarith
  have hC20η : C20 * η ≤ ε := by
    rw [hη, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [le_max_right 1 C20, hε0.le]
  set mk : ℕ → ℝ := fun k =>
    ∑ b, GenAux.qw ν (ptmeProb ρ) b * Lamhat (nB := nB) k b with hmk
  set F : ℕ → (Fin NU → Fin NM → Fin (2 ^ nA1) × Bool) → ℝ := fun k bs =>
    (NU : ℝ)⁻¹ * ∑ s, Lamhat (nB := nB) k (bs s) - mk k with hF
  set w : (Fin NU → Fin NM → Fin (2 ^ nA1) × Bool) → ℝ := fun bs =>
    ∏ s, GenAux.qw ν (ptmeProb ρ) (bs s) with hw
  have hw0 : ∀ bs, 0 ≤ w bs := fun bs => Finset.prod_nonneg fun s _ => hq0 _
  have hw1 : ∑ bs, w bs = 1 := by
    rw [hw]
    rw [← Fintype.prod_sum (fun (_ : Fin NU) (b : Fin NM → Fin (2 ^ nA1) × Bool) =>
      GenAux.qw ν (ptmeProb ρ) b)]
    simp [hq1]
  have hset : ptmeSetting ν ρ NM = settingLaw ν (ptmeProb ρ) NM := rfl
  have hbias : ∀ k ∈ Finset.Icc 2 t, |mk k - zetaPT ρ k| ≤ η / 2 := by
    intro k hk
    obtain ⟨hk2, hkt⟩ := Finset.mem_Icc.mp hk
    have hkNMr : (k : ℝ) ≤ NM := le_trans (by exact_mod_cast hkt) hNMt
    have hkNM : k ≤ NM := by exact_mod_cast hkNMr
    have hdes1 : IsExactDesign μH ν k := GenAux.design_le hdpos μH ν k (2 * t) (by omega) hν
    have h17 := (hC17 k hk2) nA1 nB NM ρ μH ν hkNM hρ hH hdes1
    rw [hset, GenAux.expect_snd_eq ν (ptmeProb ρ) hP0 hPc] at h17
    refine le_trans h17 ?_
    calc C17 k / (dimA nA1 nB : ℝ) ≤ C17m / (dimA nA1 nB : ℝ) :=
          div_le_div_of_nonneg_right (hC17ge k hk) hApos.le
      _ ≤ η / 2 := by
          rw [hη, div_le_iff₀ hApos]
          rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith [hc₁]
  have hbad : ∀ k ∈ Finset.Icc 2 t,
      ∑ bs, (if η / 2 < |F k bs| then w bs else 0) ≤ δ / t := by
    intro k hk
    obtain ⟨hk2, hkt⟩ := Finset.mem_Icc.mp hk
    have hdes2 : IsExactDesign μH ν (2 * k) :=
      GenAux.design_le hdpos μH ν (2 * k) (2 * t) (by omega) hν
    have hvar := (hC18 k hk2) nA1 nB NM ρ μH ν hρ hH hdes2
    rw [hset, GenAux.var_snd_eq ν (ptmeProb ρ) hP0 hPc,
      GenAux.expect_snd_eq ν (ptmeProb ρ) hP0 hPc] at hvar
    have hcheb := GenAux.chebyshev_discrete hNUpos (GenAux.qw ν (ptmeProb ρ))
      (fun b => Lamhat (nB := nB) k b) hq0 hq1 (mk k) rfl (η / 2) (by positivity)
    refine le_trans hcheb ?_
    have hpb := GenAux.param_bound_pt t k ht (by omega) hkt (dimA nA1 nB : ℝ) (2 ^ nA1 : ℝ)
      (2 ^ nB : ℝ) ε K (K + 1) (max (t : ℝ) (K + 1)) NU NM hAeq hdA1 hdB hε0 hKpos
      (by linarith) (le_trans (by linarith) (le_max_right _ _))
      (le_trans (by exact_mod_cast (show 1 ≤ t by omega)) (le_max_left _ _)) hNU1 hNUc hNM
    set mx := max (1 / (2 ^ nA1 : ℝ))
      (((dimA nA1 nB : ℝ) * (2 ^ nB : ℝ)) ^ k / ((2 ^ nA1 : ℝ) * (NM : ℝ) ^ k)) with hmx
    have hmx0 : 0 ≤ mx := le_trans (by positivity) (le_max_left _ _)
    have hNUη : 0 < (NU : ℝ) * (η / 2) ^ 2 := by positivity
    rw [div_le_div_iff₀ hNUη htpos]
    calc (∑ b, GenAux.qw ν (ptmeProb ρ) b * (Lamhat (nB := nB) k b - mk k) ^ 2) * t
        ≤ (C18 k * mx) * t := mul_le_mul_of_nonneg_right hvar htpos.le
      _ ≤ (C18m * mx) * t := by
          apply mul_le_mul_of_nonneg_right _ htpos.le
          exact mul_le_mul_of_nonneg_right (hC18ge k hk) hmx0
      _ = (K * mx) * δ / (4 * M ^ 2) := by rw [hK]; field_simp
      _ ≤ (NU * ε ^ 2) * δ / (4 * M ^ 2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hpb hδ0.le
      _ = δ * (NU * (η / 2) ^ 2) := by rw [hη]; field_simp; ring
  have hsumbad : ∑ k ∈ Finset.Icc 2 t, ∑ bs, (if η / 2 < |F k bs| then w bs else 0) ≤ δ := by
    calc ∑ k ∈ Finset.Icc 2 t, ∑ bs, (if η / 2 < |F k bs| then w bs else 0)
        ≤ ∑ k ∈ Finset.Icc 2 t, δ / t := Finset.sum_le_sum hbad
      _ = ((t + 1 - 2 : ℕ) : ℝ) * (δ / t) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      _ ≤ δ := by
          have h1 : ((t + 1 - 2 : ℕ) : ℝ) ≤ t := by exact_mod_cast (show t + 1 - 2 ≤ t by omega)
          calc ((t + 1 - 2 : ℕ) : ℝ) * (δ / t) ≤ t * (δ / t) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = δ := by field_simp
  set G : Set (Fin NU → Fin NM → Fin (2 ^ nA1) × Bool) :=
    {bs | ∀ k ∈ Finset.Icc 2 t, |F k bs| ≤ η / 2} with hG
  have hsub : {ω : (Fin NU → U (dimA nA1 nB)) × (Fin NU → Fin NM → Fin (2 ^ nA1) × Bool) |
      ω.2 ∈ G} ⊆ {ω | ∀ k ∈ Finset.Icc 2 t, |pPTHat ω k - ptMoment ρ k| ≤ ε} := by
    intro ω hω
    have hz : ∀ k ∈ Finset.Icc 2 t, |zetaPTHat ω k - zetaPT ρ k| ≤ 1 * η := by
      intro k hk
      have h1 : |F k ω.2| ≤ η / 2 := hω k hk
      have h2 := hbias k hk
      have : zetaPTHat ω k - zetaPT ρ k = F k ω.2 + (mk k - zetaPT ρ k) := by
        simp only [hF, zetaPTHat]; ring
      rw [this, one_mul]
      calc |F k ω.2 + (mk k - zetaPT ρ k)| ≤ |F k ω.2| + |mk k - zetaPT ρ k| := abs_add_le _ _
        _ ≤ η / 2 + η / 2 := add_le_add h1 h2
        _ = η := by ring
    intro k hk
    exact le_trans (hS20 nA1 nB ρ η (zetaPTHat ω) hρ hηpos hη1 hz k hk) hC20η
  refine le_trans ?_ (measure_mono hsub)
  show ENNReal.ofReal (1 - δ) ≤ experimentLaw ν (ptmeProb ρ) NU NM {ω | ω.2 ∈ G}
  rw [GenAux.experimentLaw_snd ν (ptmeProb ρ) hP0 hPc G]
  set g : (Fin NU → Fin NM → Fin (2 ^ nA1) × Bool) → ℝ := fun bs =>
    w bs - ∑ k ∈ Finset.Icc 2 t, (if η / 2 < |F k bs| then w bs else 0) with hg
  have hgsum : 1 - δ ≤ ∑ bs, g bs := by
    rw [hg]
    simp only
    rw [Finset.sum_sub_distrib, hw1, Finset.sum_comm]
    linarith
  have hterm_nn : ∀ bs (k : ℕ), 0 ≤ (if η / 2 < |F k bs| then w bs else 0) := by
    intro bs k; split_ifs; exact hw0 bs; exact le_refl 0
  calc ENNReal.ofReal (1 - δ) ≤ ENNReal.ofReal (∑ bs, max (g bs) 0) := by
        apply ENNReal.ofReal_le_ofReal
        exact le_trans hgsum (Finset.sum_le_sum (fun bs _ => le_max_left _ _))
    _ = ∑ bs, ENNReal.ofReal (max (g bs) 0) :=
        ENNReal.ofReal_sum_of_nonneg (fun bs _ => le_max_right _ _)
    _ ≤ _ := by
        refine Finset.sum_le_sum (fun bs _ => ?_)
        split_ifs with h
        · apply ENNReal.ofReal_le_ofReal
          refine max_le ?_ (hw0 bs)
          have : 0 ≤ ∑ k ∈ Finset.Icc 2 t, (if η / 2 < |F k bs| then w bs else 0) :=
            Finset.sum_nonneg (fun k _ => hterm_nn bs k)
          simp only [hg]
          show w bs - _ ≤ ∏ s, GenAux.qw ν (ptmeProb ρ) (bs s)
          linarith
        · have hnot : ∃ k ∈ Finset.Icc 2 t, η / 2 < |F k bs| := by
            by_contra hc
            exact h (fun k hk => not_lt.mp (fun hb => hc ⟨k, hk, hb⟩))
          obtain ⟨k, hk, hb⟩ := hnot
          have hge : w bs ≤ ∑ k ∈ Finset.Icc 2 t, (if η / 2 < |F k bs| then w bs else 0) := by
            calc w bs = (if η / 2 < |F k bs| then w bs else 0) := by rw [if_pos hb]
              _ ≤ _ := Finset.single_le_sum (f := fun k' => if η / 2 < |F k' bs| then w bs else 0)
                  (fun k' _ => hterm_nn bs k') hk
          have : g bs ≤ 0 := by simp only [hg]; linarith
          rw [max_eq_right this, ENNReal.ofReal_zero]
