-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_LevelSetLocalInj_proof_13d254e38b83
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:03:19.696735+00:00
-- url     : https://prove2.me/submissions/38ed06a5-98e4-4499-a0a3-39a486dd01b5

import Mathlib
import Definitions.hex_72.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLevelSetLocalInj
import Definitions.hex_ec.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PLevelSetLocalInj
import Theorems.hex_a4.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_hasStrictFDerivAt_eval_poly_a64b64e6ef25
import Theorems.hex_22.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_polyDiff_pi_range_eq_top_ba2f55b6d80d
import Theorems.hex_75.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_exists_prod_bijective_a2a5ac4d1b43

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace LevelSetLocalInj
theorem _root_.solution : LevelSetLocalInj.Statement := by
  intro J _ R _ f w₀ hli m hm
  let F : (J → ℂ) → (R → ℂ) := fun w i => eval w (f i)
  let L : (J → ℂ) →L[ℂ] (R → ℂ) := ContinuousLinearMap.pi fun i => polyDiff (f i) w₀
  have hF : HasStrictFDerivAt F L w₀ :=
    hasStrictFDerivAt_pi.2 fun i => hasStrictFDerivAt_eval_poly (f i) w₀
  obtain ⟨πl, hker, hran⟩ :=
    exists_prod_bijective (L : (J → ℂ) →ₗ[ℂ] (R → ℂ)) (polyDiff_pi_range_eq_top f w₀ hli) m hm
  let π : (J → ℂ) →L[ℂ] (Fin m → ℂ) := LinearMap.toContinuousLinearMap πl
  let Φ : (J → ℂ) →L[ℂ] (R → ℂ) × (Fin m → ℂ) := L.prod π
  let E := ContinuousLinearEquiv.ofBijective Φ hker hran
  let G : (J → ℂ) → (R → ℂ) × (Fin m → ℂ) := fun w => (F w, π w)
  have hG : HasStrictFDerivAt G (E : (J → ℂ) →L[ℂ] (R → ℂ) × (Fin m → ℂ)) w₀ :=
    (hF.prodMk π.hasStrictFDerivAt).congr_fderiv (ContinuousLinearEquiv.coe_ofBijective Φ hker hran).symm
  refine ⟨(hG.toOpenPartialHomeomorph G).source, (hG.toOpenPartialHomeomorph G).open_source,
    hG.mem_toOpenPartialHomeomorph_source, π, ?_⟩
  rintro x ⟨hxU, hx⟩ y ⟨hyU, hy⟩ hxy
  apply (hG.toOpenPartialHomeomorph G).injOn hxU hyU
  rw [hG.toOpenPartialHomeomorph_coe]
  exact Prod.ext (funext fun i => (hx i).trans (hy i).symm) hxy
end LevelSetLocalInj
end GroundTheory.Heights₂.Heights.LowerBoundFree
