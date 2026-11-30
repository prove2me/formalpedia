-- Prove2me | solution 1 for ThreeSum.LightMinimum.meets_w3sum_ac885d1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:17:07.090202+00:00
-- url     : https://prove2.me/submissions/6e856da4-bddb-48ee-802e-7cf85b61f2c4

import Definitions.hex_5a.hex_4d.Def_Submission_ThreeSum_LightArray
import Definitions.hex_a1.hex_5f.Def_Submission_ThreeSum_Balancing
import Definitions.hex_45.hex_dd.Def_Submission_ThreeSum_LightMinimum
import Theorems.hex_bb.hex_67.Thm_ThreeSum_LightMinimum_least_lt_of_le
import Theorems.hex_37.hex_65.Thm_Light_Ends_iteLast
import Theorems.hex_fe.hex_f7.Thm_Light_Ends_pieceThen
import Theorems.hex_77.hex_ac.Thm_Light_Ends_setLast
import Theorems.hex_4f.hex_fd.Thm_Light_Ends_skip
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
set_option autoImplicit false
open ThreeSum ThreeSum.LightMinimum
open Light
variable {lim : Limits} {P : Program} {d : ℕ}
namespace ThreeSum.LightMinimum
theorem _root_.solution {p : ℕ} (hp : P[p]? = some body) {μ : ℕ → ℤ} {src n : ℕ} (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hn : 0 < n) (hsrc : src + n ≤ lim.space) (hread : ∀ i < n, μ (src + i) = f i) :
    Meets lim P p d [src, n] μ (time n) fun r μ' => r = (least f n : ℤ) ∧ μ' = μ :=
  by
  apply Meets.of_body hp
  unfold body time
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      repeat
        with_unfolding_none
          first
          | refine _root_.Light.Ends.seqAssoc ?_
          | refine _root_.Light.Ends.skipThen ?_)
    refine _root_.Light.Ends.setToThen 0 ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [] <;>
            first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  refine
    Ends.pieceThen
      (Ends.for (T := 28 * n + 6) (Q := fun σ => σ = ⟨frame [(src : ℤ), n, least f n, n], μ⟩)
        (fun j σ => σ = ⟨frame [(src : ℤ), n, least f j, j], μ⟩) n 20 ?_ ?_ ?_ ?_ (hT := by
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [] <;>
              first
              | omega
              | (ring_nf; omega))))
      ?_
  · simp [least, update_frame_setLocal]
  · rintro j _ hj _ rfl
    have hbest : least f j < n := least_lt_of_le f hn (by omega)
    have hjread := hread j hj
    have hbread := hread (least f j) hbest
    unfold scanBody
    refine
      Ends.iteLast (fun hc => ?_) (fun hc => ?_)
        (by (
            (try have := _root_.Light.Std.space_le (by assumption))
            (try have := _root_.Light.Std.const_le (by assumption))
            simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega))
    · have hcmp : f j < f (least f j) := by simpa [hjread, hbread] using hc
      refine
        Ends.setLast ?_ (hs := by
          ( (try have := _root_.Light.Std.space_le (by assumption))
            (try have := _root_.Light.Std.const_le (by assumption))
            simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)) (hT := by
          first
          | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
                _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
              first
              | omega
              | (ring_nf; omega))
          | omega
          |
            (simp [] <;>
                first
                | omega
                | (ring_nf; omega)))
      simp [least, hcmp, update_frame_setLocal]
    · have hcmp : ¬f j < f (least f j) := by simpa [hjread, hbread] using hc
      apply Ends.skip
      simp [least, hcmp, update_frame_setLocal]
  · intro σ hcounter hshape
    exact hshape
  · rintro j _ hj _ rfl
    ( (try have := _root_.Light.Std.space_le (by assumption))
      (try have := _root_.Light.Std.const_le (by assumption))
      simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
  · intro σ hshape
    rw [hshape]
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_)
      refine _root_.Light.Ends.setToThen (least f n) ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [] <;>
              first
              | omega
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
      try with_unfolding_none refine _root_.Light.Ends.skip ?_
    exact ⟨rfl, rfl⟩
end ThreeSum.LightMinimum
