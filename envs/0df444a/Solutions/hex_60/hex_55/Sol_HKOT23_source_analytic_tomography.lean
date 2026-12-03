-- Prove2me | solution 1 for HKOT23.source_analytic_tomography
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:33:08.238157+00:00
-- url     : https://prove2.me/submissions/0dd31500-51d7-4f42-bf67-a5a9152a5d76

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_47.hex_e6.Thm_HKOT23_measuredPairLaw_probability
import Theorems.hex_8e.hex_25.Thm_HKOT23_source_reconstruction_map
import Theorems.hex_be.hex_62.Thm_HKOT23_source_statistical_bound
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_b5.hex_7a.Thm_section5_unitary_act_norm
section
set_option autoImplicit false
open MeasureTheory

namespace HKOT23







theorem measuredBatchLaw_probability {d : ℕ} (m : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) : IsProbabilityMeasure (measuredBatchLaw m μ u) := by
  letI := measuredPairLaw_probability μ u hu
  unfold measuredBatchLaw
  infer_instance

end HKOT23

end
section
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix

namespace HKOT23.PureTomography

theorem unitary_born_sum {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (u : EuclideanSpace ℂ I) (hu : ‖u‖=1) :
    (∑ i, Complex.normSq ((U *ᵥ u.ofLp) i))=1 := by
  have he := EuclideanSpace.norm_sq_eq (act U u)
  erw [section5_unitary_act_norm U hU u, hu, one_pow] at he
  simpa only [act, WithLp.ofLp_toLp, Complex.normSq_eq_norm_sq] using he.symm

theorem unitary_column_sum {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (i : I) :
    (∑ j, Complex.normSq (U j i))=1 := by
  have he := unitary_born_sum U hU (ket i) (by simp [ket])
  simpa [ket, Matrix.mulVec, dotProduct] using he













end HKOT23.PureTomography

end
section
set_option autoImplicit false

namespace HKOT23

theorem columnProjector_isHermitian {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (j : Fin d) : (columnProjector V j).IsHermitian := by
  ext i k
  simp [columnProjector, Matrix.vecMulVec, Matrix.conjTranspose_apply, mul_comm]

theorem linearEstimate_isHermitian {d m : ℕ}
    (V : Fin m → Matrix (Fin d) (Fin d) ℂ) (J : Fin m → Fin d) :
    (linearEstimate V J).IsHermitian := by
  apply Matrix.IsHermitian.sub _ Matrix.isHermitian_one
  apply Matrix.IsHermitian.smul
  · change Matrix.conjTranspose (∑ t, columnProjector (V t) (J t)) = _
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun t _ => columnProjector_isHermitian (V t) (J t))
  · exact IsSelfAdjoint.all _

theorem columnProjector_trace {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d) :
    Matrix.trace (columnProjector V j) = 1 := by
  have h := PureTomography.unitary_column_sum V hV j
  have he : Matrix.trace (columnProjector V j) =
      ((∑ i, Complex.normSq (V i j) : ℝ) : ℂ) := by
    simp only [columnProjector, Matrix.trace, Matrix.vecMulVec, Matrix.of_apply,
      Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
    congr 1
    ext i
    exact mul_comm _ _
  rw [he,h]
  norm_num

theorem linearEstimate_trace {d m : ℕ} (hm : 0 < m)
    (V : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hV : ∀ t, V t ∈ Matrix.unitaryGroup (Fin d) ℂ) (J : Fin m → Fin d) :
    Matrix.trace (linearEstimate V J) = 1 := by
  simp only [linearEstimate, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sum,
    columnProjector_trace _ (hV _) _, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Matrix.trace_one]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  have he : (((d : ℝ)+1)/(m : ℝ))*(m : ℝ)=(d : ℝ)+1 := div_mul_cancel₀ _ hm0
  rw [Complex.real_smul]
  exact_mod_cast (show (((d : ℝ)+1)/(m : ℝ))*(m : ℝ)-(d : ℝ)=1 by linarith)





end HKOT23

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23
end HKOT23
open HKOT23

theorem solution {d : ℕ} (hd : 0 < d) :
    ∃ reconstruct : Matrix (Fin d) (Fin d) ℂ → EuclideanSpace ℂ (Fin d),
      ∀ (H : IncoherentPurity.Adaptive.HaarBasis d)
        (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
        (m : ℕ) (tau : ℝ), 0 < tau → tau ≤ 1 →
        16*145920*204*72*(d:ℝ)/tau ≤ (m:ℝ) →
        let r := Real.sqrt (tau/72)
        let p := ⌈204*(Real.log (d:ℝ)+1)⌉₊
        let lam := (((1/(d:ℝ)^100)/2)*r^(2*p))/
          (((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*Real.sqrt d)
        (∀ s : ℕ, s ≤ 2*p →
          ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam) →
        ∀ u : EuclideanSpace ℂ (Fin d), ‖u‖=1 →
          (HKOT23.measuredBatchLaw m μ u).real
            {x | let v := reconstruct (linearEstimate (fun j => (x j).1.val) (fun j => (x j).2))
              ¬ (‖v‖=1 ∧ 1-tau ≤ ‖inner ℂ u v‖)} ≤ 1/(d:ℝ)^100 := by
  obtain ⟨reconstruct,hr⟩ := HKOT23.source_reconstruction_map hd
  refine ⟨reconstruct,?_⟩
  intro H μ hμ m tau ht ht1 hm
  let r := Real.sqrt (tau/72)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrsq : r^2=tau/72 := Real.sq_sqrt (by positivity)
  have hr1 : r ≤ 1 := by nlinarith
  have hmpos : 0 < m := by
    have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
    have hmR : 0 < (m:ℝ) := (div_pos (by positivity) ht).trans_le hm
    exact_mod_cast hmR
  have hs : 16*145920*(204*(d:ℝ))/r^2 ≤ (m:ℝ) := by
    rw [hrsq]
    convert hm using 1 <;> ring
  dsimp only
  intro hTPE u hu
  letI : IsProbabilityMeasure (HKOT23.measuredBatchLaw m μ u) := HKOT23.measuredBatchLaw_probability m μ u hu
  have htail := HKOT23.source_statistical_bound hd H μ u hu m r hrpos hr1 hs hTPE
  apply le_trans (measureReal_mono (μ := HKOT23.measuredBatchLaw m μ u) ?_) htail
  intro x hx
  by_contra! hgood
  let L := linearEstimate (fun j => (x j).1.val) (fun j => (x j).2)
  have hHerm : L.IsHermitian := HKOT23.linearEstimate_isHermitian _ _
  have htrace : L.trace=1 := HKOT23.linearEstimate_trace hmpos _ (fun j => (x j).1.property) _
  have hout := hr L hHerm htrace
  have he : ‖L-Matrix.vecMulVec u.ofLp (star u.ofLp)‖ ≤ r := by
    simpa only [L,Set.mem_setOf_eq,not_lt,norm_sub_rev] using hgood
  have hb := hout.2 u hu r he
  have hfinal : 1-tau ≤ ‖inner ℂ u (reconstruct L)‖ := by nlinarith
  exact hx ⟨hout.1,hfinal⟩
