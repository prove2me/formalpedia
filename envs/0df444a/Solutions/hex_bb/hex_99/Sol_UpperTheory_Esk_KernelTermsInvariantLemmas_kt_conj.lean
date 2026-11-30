-- Prove2me | solution 1 for UpperTheory.Esk.KernelTermsInvariantLemmas.kt_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:38:30.222973+00:00
-- url     : https://prove2.me/submissions/309aaa5d-7351-4510-8dd2-fb7f32c4cf81

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
import Theorems.hex_ce.hex_d0.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_block_frame_conjugation_identity
import Theorems.hex_c5.hex_bd.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_act_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelTermsInvariantLemmas
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelTermsInvariantLemmas
theorem _root_.solution (hB : B1b) (k : I → ℕ) (a : ι → Gf) (d g : GL (Fin 2) F) (z : X I) (x : Gf) :
    D.kt k a (d * g * d⁻¹) (D.act d z) (D.j d * x) = D.kt k a g z x := by
  have hT : D.Te a (d * g * d⁻¹) (D.j d * x) = D.Te a g x := by
    unfold Dat.Te
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [map_mul, map_inv]
    group
  have hQ : qq k (D.act d z) (D.act (d * g * d⁻¹) (D.act d z)) * D.J k (d * g * d⁻¹) (D.act d z) =
      qq k z (D.act g z) * D.J k g z := by
    unfold qq Dat.J
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    simp only [act_apply]
    have e : D.r v (d * g * d⁻¹) • D.r v d • z v = D.r v d • D.r v g • z v := by
      rw [smul_smul, smul_smul, ← map_mul, ← map_mul, inv_mul_cancel_right]
    rw [e, map_mul, map_mul, map_inv]
    exact block_frame_conjugation_identity hB.1 hB.2.1 hB.2.2.1 (k v) (D.r v d) (D.r v g) (z v)
  unfold Dat.kt
  rw [hT, hQ]
end UpperTheory.Esk.KernelTermsInvariantLemmas
