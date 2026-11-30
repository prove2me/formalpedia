-- Prove2me | solution 1 for GlobalTheory.SlopeGal.dn_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:20:08.178234+00:00
-- url     : https://prove2.me/submissions/437f53bb-39a5-4082-9373-23d5777547ec

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
import Definitions.hex_a0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxSlopeExtendedLatticeGaloisLe
import Theorems.hex_9a.hex_32.Thm_GlobalTheory_SlopeGal_map_eq_sum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module Matrix
noncomputable section
open GlobalTheory GlobalTheory.SlopeGal
open GlobalTheory.SlopeExt
variable {K K' V V' : Type} [Field K] [Field K'] [Algebra K K'] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K' V'] {n : ℕ} (b : Basis (Fin n) K V) (ι : V →ₛₗ[algebraMap K K'] V')
variable (c : V' →ₗ[K'] Fin n → K')
variable {b ι c}
namespace GlobalTheory.SlopeGal
theorem _root_.solution (hc : ∀ a : Fin n → K', c (∑ k, a k • ι (b k)) = a) (f : K' →ₗ[K] K) (a : K') (v : V) :
    dn b c f (a • ι v) = f a • v := by
  show ∑ k, f (c (a • ι v) k) • b k = _
  rw [map_smul, map_eq_sum b ι v, hc]
  conv_rhs => rw [← b.sum_repr v, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← Algebra.smul_def, map_smul, smul_smul, smul_eq_mul, mul_comm]
end GlobalTheory.SlopeGal
