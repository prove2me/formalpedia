-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PointArInt_proof_fb0177f7b42f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:45:14.646214+00:00
-- url     : https://prove2.me/submissions/c150a4b0-e22c-41bf-9d5f-151eada658b8

import Mathlib
import Definitions.hex_3d.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_IsArithVarBotDualBlocksUnit
import Definitions.hex_47.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ExistsIsSheetFinZero
import Definitions.hex_61.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveDegree
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_ba.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PPointArInt
import Theorems.hex_b2.hex_47.Thm_P2M_GroundTheory_Heights__Heights_PointArithIntersection_logNorm_smul_6dcf290a87aa
import Theorems.hex_52.hex_13.Thm_P2M_GroundTheory_Heights__Heights_PointArithIntersection_sum_reps_eq_be09dc743a8b
import Theorems.hex_a5.hex_18.Thm_P2M_GroundTheory_Heights__Heights_PointArithIntersection_sum_ringHom_restrict_c82ad83b448b
import Theorems.hex_b4.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CoordCurveDegree_X_mem_of_eq_zero_e9e44dbdbf54
import Theorems.hex_8c.hex_24.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CoordCurveDegree_degC_eq_80dfcab035ff
import Theorems.hex_2e.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityPointsSum_holds_proof_b23824763472


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open PointArithIntersection IndefiniteRowSideFullHecke.HeightsSet.CoordCurveDegree
namespace GroundTheory.Heights₂.Heights
namespace PointArInt
theorem _root_.solution : PointArInt.Statement := by
  intro T _ K' _ _ y A s hP hs
  classical
  obtain ⟨c0, hc0⟩ := hP.2.1.2.2 ()
  let c : Unit → T := fun _ => c0
  have hc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k h => hc0 (X_mem_of_eq_zero h)
  obtain ⟨R, hR, hU, hsum⟩ := Inter.regularityPointsSum_holds.proof Unit (fun _ => T) (mCoordIdeal y) hP
  have harInt : arInt (mCoordIdeal y) s A (Fin.elim0 : Fin 0 → HermLine (fun _ : Unit => T)) =
      ∑ t ∈ R, logNorm A s t := by
    unfold arInt
    have e0 : (fun (j : Fin 0) (z : (Σ _ : Unit, T) → ℂ) =>
        Real.log (((Fin.elim0 j : HermLine (fun _ : Unit => T))).h z)) =
        (Fin.elim0 : Fin 0 → ((Σ _ : Unit, T) → ℂ) → ℝ) := funext fun j => j.elim0
    rw [e0]
    apply hsum
    rintro z z' - ⟨d, hd, rfl⟩
    exact logNorm_smul hs (d ()) (hd ()) z'
  set κ := blockFnField y
  have hσ : ∀ σ : K' →+* ℂ, logNorm A s (fun p => σ (y p)) =
      logNorm A s (ptOf y c ((σ.toRatAlgHom).comp (IsScalarTower.toAlgHom ℚ κ K'))) := by
    intro σ
    have hy0 : σ (y ⟨(), c0⟩) ≠ 0 := (map_ne_zero σ).mpr (hc ())
    have e : (fun p => σ (y p)) = fun p => σ (y ⟨(), c0⟩) *
        ptOf y c ((σ.toRatAlgHom).comp (IsScalarTower.toAlgHom ℚ κ K')) p := by
      funext p
      have : ptOf y c ((σ.toRatAlgHom).comp (IsScalarTower.toAlgHom ℚ κ K')) p =
          σ (y p / y ⟨(), c0⟩) := rfl
      rw [this, map_div₀]
      field_simp
    rw [e, logNorm_smul hs _ hy0]
  rw [harInt, sum_reps_eq hP hc R hR hU (logNorm A s) (fun t ht z => logNorm_smul hs t ht z),
    Finset.sum_congr rfl (fun σ _ => hσ σ),
    sum_ringHom_restrict κ (fun φ => logNorm A s (ptOf y c φ)), degC_eq hP,
    AlgHom.natCard_of_splits ℚ κ ℂ fun _ => IsAlgClosed.splits _, ← Module.finrank_mul_finrank ℚ κ K']
  push_cast
  ring
end PointArInt
end GroundTheory.Heights₂.Heights
