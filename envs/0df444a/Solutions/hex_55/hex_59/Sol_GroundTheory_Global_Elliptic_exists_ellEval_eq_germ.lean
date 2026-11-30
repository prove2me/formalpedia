-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.exists_ellEval_eq_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:37:01.163778+00:00
-- url     : https://prove2.me/submissions/3b81242d-4fa2-4f92-b95e-8d67f0d49c47

import Mathlib
import Definitions.hex_e0.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicGerm
import Definitions.hex_71.hex_5e.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationGroup
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_d9.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicPoints
import Theorems.hex_a4.hex_14.Thm_GroundTheory_Global_Elliptic_ellEval_genX
import Theorems.hex_49.hex_55.Thm_GroundTheory_Global_Elliptic_ellEval_genY
import Theorems.hex_21.hex_6f.Thm_GroundTheory_Global_Elliptic_exists_rational_weierstrassP
import Theorems.hex_52.hex_dd.Thm_GroundTheory_Global_Elliptic_germ_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable (L : PeriodPair)
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {f : ℂ → ℂ} (hf : IsEllipticFunction L f) :
    ∃ a, ellEval L a = germ f := by
  obtain ⟨P, Q, R, S, hQ, hS, heq⟩ := exists_rational_weierstrassP hf
  have m℘ := L.meromorphic_weierstrassP
  have md := L.meromorphic_derivWeierstrassP
  have mP := meromorphic_eval_comp m℘ P
  have mQ := meromorphic_eval_comp m℘ Q
  have mR := meromorphic_eval_comp m℘ R
  have mS := meromorphic_eval_comp m℘ S
  have h2 : (2 : MeroField) * germ (fun z ↦ ℘'[L] z / 2) = germ ℘'[L] := by
    rw [show (fun z ↦ ℘'[L] z / 2) = ℘'[L] / fun _ ↦ (2 : ℂ) from rfl,
      germ_div md (Meromorphic.const 2), germ_const, map_ofNat]
    have h2ne : (2 : MeroField) ≠ 0 := by
      rw [← map_ofNat (algebraMap ℂ MeroField) 2]
      exact (_root_.map_ne_zero _).2 two_ne_zero
    exact mul_div_cancel₀ _ h2ne
  refine ⟨aeval (genX (weierstrassCurve L)) P / aeval (genX (weierstrassCurve L)) Q +
    2 * genY (weierstrassCurve L) * (aeval (genX (weierstrassCurve L)) R /
      aeval (genX (weierstrassCurve L)) S), ?_⟩
  rw [map_add, map_mul, map_mul, map_div₀, map_div₀, map_ofNat, ← aeval_algHom_apply,
    ← aeval_algHom_apply, ← aeval_algHom_apply, ← aeval_algHom_apply, ellEval_genX, ellEval_genY,
    h2, germ_aeval m℘ P, germ_aeval m℘ Q, germ_aeval m℘ R, germ_aeval m℘ S, ← germ_div mP mQ,
    ← germ_div mR mS, ← germ_mul md (mR.div mS), ← germ_add (mP.div mQ) (md.mul (mR.div mS))]
  exact (germ_congr hf.1 heq).symm
end GroundTheory.Global.Elliptic
