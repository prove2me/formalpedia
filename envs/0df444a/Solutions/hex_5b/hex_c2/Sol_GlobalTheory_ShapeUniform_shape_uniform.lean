-- Prove2me | solution 1 for GlobalTheory.ShapeUniform.shape_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:17:57.023449+00:00
-- url     : https://prove2.me/submissions/85799c5a-1ef5-421a-bc0b-5a5c9308a6e6

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CapLeWidth
import Definitions.hex_05.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThreeLeSplitAt
import Theorems.hex_7a.hex_6a.Thm_GlobalTheory_ShapeUniform_size_at
import Theorems.hex_9c.hex_ae.Thm_GlobalTheory_ShapeUniform_windows_at
import Theorems.hex_56.hex_b9.Thm_GlobalTheory_ShapeUniform_excess_at
import Theorems.hex_ff.hex_a1.Thm_GlobalTheory_ShapeUniform_top_excess_at
import Theorems.hex_15.hex_9f.Thm_GlobalTheory_ShapeUniform_two_w_at
import Theorems.hex_93.hex_21.Thm_GlobalTheory_ShapeUniform_card_at
import Theorems.hex_50.hex_2c.Thm_GlobalTheory_ShapeUniform_rank_at
import Theorems.hex_bf.hex_5b.Thm_GlobalTheory_ShapeUniform_xa_at
import Theorems.hex_53.hex_11.Thm_GlobalTheory_ShapeUniform_cap_width_at
import Theorems.hex_50.hex_d2.Thm_GlobalTheory_ShapeUniform_cap_fill_at
import Theorems.hex_fa.hex_8c.Thm_GlobalTheory_ShapeUniform_gap_at
import Theorems.hex_eb.hex_16.Thm_GlobalTheory_ShapeUniform_three_le_split_at
import Theorems.hex_da.hex_8f.Thm_GlobalTheory_AlTop_al_le_rowLen_sub
import Theorems.hex_89.hex_02.Thm_GlobalTheory_ShNums_pow_six_le_exp
import Theorems.hex_e0.hex_ad.Thm_GlobalTheory_ShapeRows_ent_cap
import Theorems.hex_7d.hex_d5.Thm_GlobalTheory_ShapeRows_ent_row
import Theorems.hex_f8.hex_38.Thm_GlobalTheory_ShapeRows_ent_size
import Theorems.hex_ee.hex_69.Thm_GlobalTheory_scale_one_lt_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory GlobalTheory.ShapeUniform
variable {eps : ℝ} (Fm : FamP eps) {x : ℝ}
namespace GlobalTheory.ShapeUniform
theorem _root_.solution : ∀ eps : ℝ, ∃ x0 : ℝ, ∀ (Fm : FamP eps), ∀ x ≥ x0, Fm.x1 < x → ∀ (i : Fm.Ix x) (Ee : OrbitPlaces.Ent (Fm.D x i)), OrbitPlaces.Shape (Fm.D x i) (Fm.L x i) (Fm.Gx x i) Ee ∧ (∀ u, ∀ j < (Fm.D x i).R.m, ∀ t ∈ (Fm.D x i).host.TT, Ee.row u j (false, t) 0 - Ee.row u j (false, t) 1 ≤ 2 * (Fm.L x i).sc.a) ∧ 3 ≤ (Fm.D x i).host.splitBound := by
  intro eps
  by_cases he : 0 < eps
  · obtain ⟨x0, hx0⟩ := GlobalTheory.ShNums.pow_six_le_exp he
    refine ⟨max x0 ((3 : ℝ) ^ (5 / eps)), fun Fm x hx hx1 i Ee => ?_⟩
    have hg : Big eps x := hx0 x (le_trans (le_max_left _ _) hx)
    have h3 : (3 : ℝ) ^ (5 / eps) ≤ x := le_trans (le_max_right _ _) hx
    have hx3 : (3 : ℝ) ≤ x := by linarith [hg.1]
    refine ⟨?_, fun u j hj t ht => ?_, three_le_split_at Fm he h3 hx1 i⟩
    · exact
        { wpos := fun j hj z => by
            have h2 := (windows_at Fm hx1 i hg j hj z).1
            obtain ⟨-, -, -, -, -, -, -, -, hw, -⟩ := size_at Fm hx1 i hg
            linarith
          low := fun u j hj z hz => by
            rw [GlobalTheory.ShapeRows.ent_size Ee u j hj z]
            exact excess_at Fm hx1 i hg u j hj z hz
          top := fun u j hj z hz => by
            rw [GlobalTheory.ShapeRows.ent_size Ee u j hj z, GlobalTheory.ShapeRows.ent_row Ee u j hj z]
            exact top_excess_at Fm hx1 i hg u j hj z hz
          top1 := fun u j hj z hz => by
            rw [GlobalTheory.ShapeRows.ent_row Ee u j hj z]
            exact two_w_at Fm hx1 i hg u j hj z hz
          sizeA := fun u j hj z => by
            rw [GlobalTheory.ShapeRows.ent_size Ee u j hj z]
            exact card_at Fm hx1 i hg u j hj z
          rankA := rank_at Fm hx3 hx1 i
          xa := ⟨xa_at Fm hx1 i hg, GlobalTheory.scale_one_lt_a _⟩
          capW := fun u j hj z => by
            rw [GlobalTheory.ShapeRows.ent_cap Ee u j hj z]
            exact cap_width_at Fm hx1 i hg u j hj z
          alG := fun u j hj t ht => by
            rw [GlobalTheory.ShapeRows.ent_row Ee u j hj, GlobalTheory.ShapeRows.ent_row Ee u j hj]
            exact GlobalTheory.AlTop.al_le_rowLen_sub (Fm.L x i) u j hj t ht
          capG := fun u j hj z => by
            rw [GlobalTheory.ShapeRows.ent_cap Ee u j hj z]
            exact cap_fill_at Fm hx1 i u j hj z }
    · rw [GlobalTheory.ShapeRows.ent_row Ee u j hj, GlobalTheory.ShapeRows.ent_row Ee u j hj]
      exact gap_at Fm hx1 i hg u j hj t ht
  · refine ⟨0, fun Fm x _ _ i Ee => absurd ?_ he⟩
    obtain ⟨i0⟩ := Fm.Ix_zero
    rw [← Fm.L_eps 0 i0]
    exact (Fm.L 0 i0).sc.eps_pos
end GlobalTheory.ShapeUniform
