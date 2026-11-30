-- Prove2me | solution 1 for Formalism.L2.Col.ipFr_evV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:02:15.514018+00:00
-- url     : https://prove2.me/submissions/08f095e1-d514-401e-8818-c7b036d75cad

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Theorems.hex_f4.hex_0c.Thm_Formalism_L2_Col_pairVr_nfAll
import Theorems.hex_36.hex_66.Thm_Formalism_L2_Col_fnOf_mul
import Theorems.hex_81.hex_74.Thm_Formalism_L2_Col_evV_apply
import Theorems.hex_58.hex_79.Thm_Formalism_L2_Col_ipFr_apply
import Theorems.hex_7c.hex_82.Thm_Formalism_L2_Col_nfL_apply
import Theorems.hex_9b.hex_2c.Thm_Formalism_L2_Col_polOf_fnOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {E K : Type} [Field E] [Field K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (emb : ι → E →+* K) (J : Matrix (Fin n) (Fin n) E) (lam : ι → DomWeight n) (s : K →+* ℂ)
    (o : Frames (gramC J (embAt s emb))) (ho : ∀ τ, (o.1 τ)ᴴ * gramC J (embAt s emb) τ * o.1 τ = 1)
    (F F' : VV K lam) (hF : ∀ m, s (star (F.1.coeff m)) = star (s (F.1.coeff m))) :
    ipFr (gramC J (embAt s emb)) lam o (evV emb J lam s F) (evV emb J lam s F') = s (pairVr emb lam J F F') := by
  have e1 : (1 : ι → Matrix (Fin n) (Fin n) ℂ) = fun τ => o.1 τ * (o.1 τ)⁻¹ := by
    funext τ
    rw [Matrix.mul_nonsing_inv _ (isUnit_det_fr o τ)]
    rfl
  have hc : (∏ τ, (o.1 τ).det ^ shiftOf lam τ) * star (∏ τ, (o.1 τ).det ^ shiftOf lam τ) =
      ((∏ τ, ‖(o.1 τ).det‖ ^ (2 * shiftOf lam τ) : ℝ) : ℂ) := by
    rw [star_prod, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [star_zpow₀, ← mul_zpow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, _root_.zpow_mul,
      Complex.ofReal_zpow]
    congr 1
  rw [pairVr_nfAll emb J lam s o ho F F' hF, evV_apply, evV_apply, e1, fnOf_mul, fnOf_mul, ipFr_apply, polOf_fnOf, polOf_fnOf,
    ← nfL_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply, nfL_apply, smul_smul, starRingEnd_apply, hc, smul_eq_mul]
end Formalism.L2.Col
