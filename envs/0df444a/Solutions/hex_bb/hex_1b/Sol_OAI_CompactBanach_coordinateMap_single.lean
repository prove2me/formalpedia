-- Prove2me | solution 1 for OAI.CompactBanach.coordinateMap_single
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T07:23:17.241798+00:00
-- url     : https://prove2.me/submissions/a9990412-7e3f-4cea-933f-3994d9af9428

-- Generated from openai/math@1581d4c lean/OAI/Geometry/DoublingHilbert/CoordinateMap.lean:L19-L42
-- (upload_full_project.md Phase 4): solution for node OAI.CompactBanach.coordinateMap_single. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_49.hex_70.Def_CompactBanach
import Definitions.hex_84.hex_fe.Def_OAI_Geometry_DoublingHilbert_Construction
import Definitions.hex_1b.hex_d0.Def_OAI_Geometry_DoublingHilbert_Derivatives
import Definitions.hex_05.hex_7c.Def_OAI_Geometry_DoublingHilbert_Integration
import Definitions.hex_f2.hex_5f.Def_OAI_Geometry_DoublingHilbert_Rectangles
import Definitions.hex_7e.hex_e8.Def_OAI_Geometry_DoublingHilbert_Grids
import Definitions.hex_c3.hex_bb.Def_OAI_Geometry_DoublingHilbert_SelectedSheets
import Definitions.hex_22.hex_1d.Def_OAI_Geometry_DoublingHilbert_Energy
import Definitions.hex_68.hex_8c.Def_OAI_Geometry_DoublingHilbert_Crossings
import Definitions.hex_19.hex_1c.Def_OAI_Geometry_DoublingHilbert_Doubling
import Definitions.hex_65.hex_10.Def_OAI_Geometry_DoublingHilbert_CoordinateSupport
import Definitions.hex_a1.hex_b0.Def_OAI_Geometry_DoublingHilbert_CoordinateMap

-- ---- from OAI.Geometry.DoublingHilbert.CoordinateMap ----
namespace OAI

open Set Metric
open scoped BigOperators
noncomputable section
namespace CompactBanach
open DoublingHilbert

theorem coordinateMap_single {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (I : Finset ℕ) (v : I → B) (hv : ∀ i, ‖v i‖ ≤ 1) (j : ℕ) (a : ℝ) :
    ‖coordinateMap I v (lp.single 2 j a)‖ ≤ |a| := by
  classical
  change ‖∑ i : I, (lp.single 2 j a : RealL2) i • v i‖ ≤ |a|
  by_cases hj : j ∈ I
  · have he : (∑ i : I, (lp.single 2 j a : RealL2) i • v i) = a • v ⟨j, hj⟩ := by
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp [lp.single_apply]
      · intro i _ hi
        have hne : (i : ℕ) ≠ j := by
          intro heq
          exact hi (Subtype.ext heq)
        rw [lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 j a hne, zero_smul]
      · simp
    rw [he, norm_smul, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left (hv ⟨j, hj⟩) (abs_nonneg a)
  · have he : (∑ i : I, (lp.single 2 j a : RealL2) i • v i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hne : (i : ℕ) ≠ j := by rintro rfl; exact hj i.property
      rw [lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 j a hne, zero_smul]
    rw [he, norm_zero]
    exact abs_nonneg a

end CompactBanach
end

end OAI

-- ---- platform node ----
open OAI OAI.CompactBanach
open Set Metric
open scoped BigOperators
open DoublingHilbert


theorem solution : type_of% @_root_.OAI.CompactBanach.coordinateMap_single := @_root_.OAI.CompactBanach.coordinateMap_single
