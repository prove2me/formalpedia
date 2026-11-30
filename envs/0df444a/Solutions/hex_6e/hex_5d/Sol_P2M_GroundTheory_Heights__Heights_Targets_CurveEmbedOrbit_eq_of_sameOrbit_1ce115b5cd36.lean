-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_eq_of_sameOrbit_1ce115b5cd36
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:11:51.269776+00:00
-- url     : https://prove2.me/submissions/1a33ab3b-cb35-4ce5-ba19-aa43c930526a

import Mathlib
import Definitions.hex_87.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveEmbedOrbit
import Definitions.hex_76.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveOrbitEmbedding
import Definitions.hex_b3.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveEmbedOrbit
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_26.hex_45.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_eval_comp_f13863aa455d
import Theorems.hex_35.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_eval_smul_bb8a8ecb9ad8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GroundTheory.Heights₂.Heights.Inter
open GroundTheory.Heights₂.Heights.Targets.CurveEmbedOrbit
namespace GroundTheory.Heights₂.Heights.Targets.CurveEmbedOrbit
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    {y : (Σ k, ι k) → Ω} (hB : Birational y) {σ τ : Ω →+* ℂ}
    (hst : SameOrbit (fun p => σ (y p)) (fun p => τ (y p))) : σ = τ := by
  obtain ⟨c, hc, hcy⟩ := hst
  ext s
  obtain ⟨d, g, h, hg, hh, hh0, hgs⟩ := hB s
  have key : ∀ ρ : Ω →+* ℂ, ρ s * eval (fun p => ρ (y p)) (map (Int.castRingHom ℂ) h) =
      eval (fun p => ρ (y p)) (map (Int.castRingHom ℂ) g) := fun ρ => by
    rw [CurveOrbit.eval_comp, CurveOrbit.eval_comp, hgs, map_mul]
  have e1 := key σ
  have e2 := key τ
  rw [hcy, CurveOrbit.eval_smul _ _ hh, CurveOrbit.eval_smul _ _ hg] at e1
  have hE : eval (fun p => τ (y p)) (map (Int.castRingHom ℂ) h) ≠ 0 := by
    rw [CurveOrbit.eval_comp]
    exact (map_ne_zero τ).mpr hh0
  have hC : (∏ k, c k ^ d k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc k)
  apply mul_right_cancel₀ (mul_ne_zero hC hE)
  linear_combination e1 - (∏ k, c k ^ d k) * e2
end GroundTheory.Heights₂.Heights.Targets.CurveEmbedOrbit
