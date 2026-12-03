-- Prove2me | solution 1 for HKOT23.BHH.pureHaar_unitary_invariant
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:49.610188+00:00
-- url     : https://prove2.me/submissions/370fe7bd-5b58-4187-8261-fccbc54075a8

import Definitions.hex_10.hex_dc.Def_HKOT23Verified_HKOT23HaarMomentInvariance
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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)
attribute [local instance] HKOT23.BHH.momentInvariantSourceMeasurable

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (U : IncoherentPurity.Adaptive.Unitary d) :
    (pureHaar H).map (fun v => U.val.mulVec v)=pureHaar H := by
  let C := fun V : IncoherentPurity.Adaptive.Unitary d => fun i => V.val i ⟨0,hd⟩
  have hC : Continuous C := continuous_pi (fun i =>
    (continuous_apply (⟨0,hd⟩ : Fin d)).comp ((continuous_apply i).comp continuous_subtype_val))
  have hU : Continuous (fun v : Fin d → ℂ => U.val.mulVec v) := by fun_prop
  have hL : Continuous (fun V : IncoherentPurity.Adaptive.Unitary d => U*V) := by fun_prop
  have he : (fun v : Fin d → ℂ => U.val.mulVec v) ∘ C=C ∘ (fun V => U*V) := by
    funext V i
    rfl
  rw [pureHaar,dif_pos hd]
  change (H.law.map C).map (fun v : Fin d → ℂ => U.val.mulVec v)=H.law.map C
  rw [Measure.map_map hU.measurable hC.measurable,he,
    ← Measure.map_map hC.measurable hL.measurable,H.invariant U]
