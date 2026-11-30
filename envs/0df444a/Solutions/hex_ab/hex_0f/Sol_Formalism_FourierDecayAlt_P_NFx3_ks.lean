-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.ks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:53:10.335714+00:00
-- url     : https://prove2.me/submissions/b8d7d2a6-eafe-4cdc-a142-c514d0313b12

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_47.hex_2d.Thm_Formalism_FourierDecayAlt_P_NFx3_coe_smulEnd
import Theorems.hex_3f.hex_e0.Thm_Formalism_FourierDecayAlt_P_NFx3_T_slice
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable (Xo : ActualOps k r z z' π π')
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution (Y0 : ℂ) {ι : Type*} [Fintype ι] (x : ι → ℂ) {c : Fin r → ℂ} (hc : c ∈ OmX r)
    (dec : ι → Mx k r → (Wq →L[ℂ] Wp))
    (hsm : ∀ σ, SmoothLev k r (Fin.last r) (Qx5.Dp k r z z') (dec σ))
    (hev : ∀ σ, ∀ g ∈ Glev k r (Fin.last r) ∩ Qx5.Dp k r z z',
      tL k r z z' (Fin.last r) Y0 1 1 (dec σ) g = ((GGl k r z z' g : ℂ) * x σ) • dec σ g) (p : ℂ[X]) :
    ∀ (Ψ : RadSp k r z z' π π') (a : ι → ℂ),
      (∀ g ∈ Glev k r (Fin.last r) ∩ Qx5.Dp k r z z', (Ψ : Fn k r (Wq →L[ℂ] Wp)) c g = ∑ σ, a σ • dec σ g) →
      ∀ g ∈ Glev k r (Fin.last r) ∩ Qx5.Dp k r z z',
        ((aeval (Xo.fn 5 * Xo.t Y0 1 1) p Ψ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g =
          ∑ σ, (p.eval (x σ) * a σ) • dec σ g := by
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro b Ψ a hΨ g hg
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, coe_smulEnd]
    simp only [Module.End.one_apply, hΨ g hg, Finset.smul_sum, smul_smul, Polynomial.eval_C]
  · intro p q hp hq Ψ a hΨ g hg
    rw [map_add]
    simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, hp Ψ a hΨ g hg, hq Ψ a hΨ g hg,
      Polynomial.eval_add, add_mul, add_smul, Finset.sum_add_distrib]
  · intro n b ih Ψ a hΨ g hg
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, Module.End.mul_apply,
      ih _ (fun σ => x σ * a σ) (fun g' hg' => T_slice Xo Y0 x hc dec hsm hev Ψ a hΨ hg') g hg]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    congr 1
    ring
end Formalism.FourierDecayAlt.P.NFx3
