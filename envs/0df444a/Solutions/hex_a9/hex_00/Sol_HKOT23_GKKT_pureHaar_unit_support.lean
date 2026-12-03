-- Prove2me | solution 1 for HKOT23.GKKT.pureHaar_unit_support
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:53.339954+00:00
-- url     : https://prove2.me/submissions/44f7f20b-19b9-4972-87f3-c1377b6d0817

import Definitions.hex_0d.hex_bb.Def_HKOT23Verified_HKOT23PureHaarSupport
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_b5.hex_7a.Thm_section5_unitary_act_norm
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar)
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable
theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d) :
    ∀ᵐ v ∂pureHaar H, ‖WithLp.toLp 2 v‖ = (1:ℝ) := by
  rw [pureHaar,dif_pos hd]
  have hc : Continuous (fun U : IncoherentPurity.Adaptive.Unitary d =>
    fun i => U.val i ⟨0,hd⟩) := by
    exact continuous_pi (fun i => (continuous_apply (⟨0,hd⟩ : Fin d)).comp
      ((continuous_apply i).comp continuous_subtype_val))
  apply (ae_map_iff (μ := H.law) hc.measurable.aemeasurable (isClosed_eq (by fun_prop) continuous_const).measurableSet).mpr
  apply Filter.Eventually.of_forall
  intro U
  have hs := HKOT23.PureTomography.unitary_column_sum U.val U.property ⟨0,hd⟩
  have hn : ‖(WithLp.toLp 2 (fun i => U.val i ⟨0,hd⟩) : EuclideanSpace ℂ (Fin d))‖^2=1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [WithLp.toLp_ofLp,Complex.normSq_eq_norm_sq] using hs
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => U.val i ⟨0,hd⟩) : EuclideanSpace ℂ (Fin d))]
