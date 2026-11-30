-- Prove2me | solution 1 for LevelTowerAlt.exists_max_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:45:55.645665+00:00
-- url     : https://prove2.me/submissions/514da836-6996-4f3d-a393-c467a2255f31

import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_22.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RatProductFormulaStatement
import Definitions.hex_2a.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsOfNonzeroAdelicStatement
import Definitions.hex_65.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ProductFormulaLogNormsStatement
import Definitions.hex_ff.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsExtDegreeAdelicStatement
import Definitions.hex_bf.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicLogIdealMaxElementStatement
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealMulSpanMapStatement
import Definitions.hex_9b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogIdealEqLogAbsNormStatement
import Definitions.hex_a6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealSupportFiniteStatement
import Definitions.hex_d3.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRingStatement
import Definitions.hex_02.hex_ef.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsCoordLattice
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9f.hex_f7.Thm_GlobalTheory_T_log_ideal_mul_span_map
import Theorems.hex_d4.hex_21.Thm_GlobalTheory_T_padic_embedding_discrete_valuation_ring
import Theorems.hex_6e.hex_f3.Thm_GlobalTheory_T_padic_logIdeal_max_element
import Theorems.hex_ec.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_det_mem_detIdeal_f7c7f520f21e
import Theorems.hex_41.hex_7a.Thm_PositivityTheory_Xgf_log_ideal_mul_span_map
import Theorems.hex_89.hex_bb.Thm_PositivityTheory_Xgf_padic_logIdeal_max_element
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GroundTheory.Heights₂.Heights
variable {L : Type} [Field L] [NumberField L]
namespace LevelTowerAlt
theorem _root_.solution {n : ℕ} (E : Submodule (𝓞 L) (Fin n → 𝓞 L)) (hD : detIdeal E ≠ ⊥) (p : Nat.Primes)
    (j : L →+* ℂ_[p]) :
    ∃ (v : Fin n → Fin n → 𝓞 L) (u : 𝓞 L), (∀ i, v i ∈ E) ∧ (Matrix.of v).det ≠ 0 ∧
      logIdeal (j.comp (algebraMap (𝓞 L) L)) (detIdeal E) = Real.log ‖j (((Matrix.of v).det : 𝓞 L) : L)‖ ∧
      ‖j (u : L)‖ = 1 ∧ ∀ w ∈ E, ∃ t : Fin n → 𝓞 L, u • w = ∑ k, t k • v k := by
  classical
  have hj'inj : Function.Injective (j.comp (algebraMap (𝓞 L) L)) :=
    j.injective.comp (IsFractionRing.injective (𝓞 L) L)
  obtain ⟨V, -, hV, hVO, -⟩ := GlobalTheory.T.padic_embedding_discrete_valuation_ring L p j
  have hle1 : ∀ r : 𝓞 L, ‖(j.comp (algebraMap (𝓞 L) L)) r‖ ≤ 1 := fun r => (hV _).2 (hVO r)
  obtain ⟨a, haI, ha0, hamax, hlog⟩ := GlobalTheory.T.padic_logIdeal_max_element L p _ (detIdeal E) hj'inj hD
  have hapos : 0 < ‖(j.comp (algebraMap (𝓞 L) L)) a‖ :=
    norm_pos_iff.2 (fun h => ha0 (hj'inj (by rw [h, map_zero])))
  obtain ⟨v, hvE, hv⟩ : ∃ v : Fin n → Fin n → 𝓞 L, (∀ i, v i ∈ E) ∧
      ‖(j.comp (algebraMap (𝓞 L) L)) a‖ ≤ ‖(j.comp (algebraMap (𝓞 L) L)) (Matrix.of v).det‖ := by
    by_contra hcon
    push_neg at hcon
    have hall : ∀ x ∈ detIdeal E, ‖(j.comp (algebraMap (𝓞 L) L)) x‖ < ‖(j.comp (algebraMap (𝓞 L) L)) a‖ := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨v, hv, rfl⟩ := hx
        exact hcon v hv
      | zero => simpa using hapos
      | add x y _ _ hx hy =>
        rw [map_add]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
      | smul r x _ hx =>
        rw [smul_eq_mul, map_mul, norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hle1 r)) hx
    exact lt_irrefl _ (hall a haI)
  have hdI : (Matrix.of v).det ∈ detIdeal E := det_mem_detIdeal E v hvE
  have hdeq : ‖(j.comp (algebraMap (𝓞 L) L)) (Matrix.of v).det‖ = ‖(j.comp (algebraMap (𝓞 L) L)) a‖ :=
    le_antisymm (hamax _ hdI) hv
  have hd0 : (Matrix.of v).det ≠ 0 := by
    intro h
    rw [h, map_zero, norm_zero] at hdeq
    linarith
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hdI)
  have hspan0 : Ideal.span {(Matrix.of v).det} ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot] at hJ
    exact hspan0 hJ
  obtain ⟨hmul, hsing, -⟩ := GlobalTheory.T.log_ideal_mul_span_map L p _ hj'inj
  have hJlog : logIdeal (j.comp (algebraMap (𝓞 L) L)) J = 0 := by
    have := hmul _ J hD hJ0
    rw [← hJ, hsing, hdeq, hlog] at this
    linarith
  obtain ⟨u, huJ, hu0, -, hulog⟩ := GlobalTheory.T.padic_logIdeal_max_element L p _ J hj'inj hJ0
  have hu1 : ‖(j.comp (algebraMap (𝓞 L) L)) u‖ = 1 := by
    have hpos : 0 < ‖(j.comp (algebraMap (𝓞 L) L)) u‖ :=
      norm_pos_iff.2 (fun h => hu0 (hj'inj (by rw [h, map_zero])))
    rw [hJlog] at hulog
    rw [← Real.exp_log hpos, ← hulog, Real.exp_zero]
  refine ⟨v, u, hvE, hd0, ?_, hu1, ?_⟩
  · rw [hlog, ← hdeq]
    rfl
  · intro w hw
    have hc : ∀ k, u * (Matrix.of (Function.update v k w)).det ∈ Ideal.span {(Matrix.of v).det} := by
      intro k
      rw [hJ, mul_comm u]
      refine Ideal.mul_mem_mul (det_mem_detIdeal E _ fun i => ?_) huJ
      by_cases h : i = k
      · subst h
        simpa using hw
      · simpa [h] using hvE i
    choose t ht using fun k => Ideal.mem_span_singleton'.1 (hc k)
    refine ⟨t, ?_⟩
    have hcr := Matrix.mulVec_cramer (Matrix.transpose (Matrix.of v)) w
    have hcr_apply : ∀ k, Matrix.cramer (Matrix.transpose (Matrix.of v)) w k = (Matrix.of (Function.update v k w)).det := by
      intro k
      rw [Matrix.cramer_apply, Matrix.updateCol_transpose, Matrix.det_transpose]
      rfl
    apply smul_right_injective (Fin n → 𝓞 L) hd0
    funext i
    have hi := congrFun hcr i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, hcr_apply,
      Matrix.det_transpose, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [Finset.mul_sum]
    calc (Matrix.of v).det * (u * w i) = u * ((Matrix.of v).det * w i) := by ring
      _ = u * ∑ k, v k i * (Matrix.of (Function.update v k w)).det := by rw [hi]
      _ = ∑ k, (Matrix.of v).det * (t k * v k i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        linear_combination (-(v k i)) * ht k
end LevelTowerAlt
