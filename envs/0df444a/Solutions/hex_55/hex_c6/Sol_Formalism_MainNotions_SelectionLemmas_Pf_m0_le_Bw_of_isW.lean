-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.m0_le_Bw_of_isW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:09:45.306468+00:00
-- url     : https://prove2.me/submissions/42e1f76e-2c6f-45cd-b6bb-349c50b23ad0

import Definitions.hex_65.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialDegreeAtW
import Definitions.hex_15.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_M0LeBwOfIsW
import Theorems.hex_1d.hex_d4.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_Bdeg_bounds
import Theorems.hex_8c.hex_48.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_c_bounds
import Theorems.hex_d1.hex_36.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_fr_prev_lt
import Theorems.hex_e9.hex_06.Thm_Formalism_MainNotions_SelectionLemmas_Pf_basics
import Theorems.hex_f1.hex_f2.Thm_Formalism_MainNotions_SelectionLemmas_Pf_top_count_lower_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hX : X.Hyp p K) (hLa : 1088 ≤ X.CLa) (hk : 1088 ≤ X.Ck) (j : ℤ) (b : ℤ → ℕ)
    (hA : X.AdmLL p K j b) (x : ℤ) (hx : x ∈ X.F.letters j) (hW : X.F.IsW j x) : (X.m0 K : ℤ) ≤ X.Bw p K j x := by
  classical
  have hV := hX.valid
  have h41 := (top_count_lower_bounds 1088 (by norm_num) p n' r K X hX hLa hk).1
  have hlt : x < X.F.fr j 0 := by
    have h1 : x ≤ X.F.fr (j - 1) (r - 1) := hW
    have h2 := TE.fr_prev_lt hV j
    omega
  have hB := (TE.Bdeg_bounds hX hk h41 j b hA x hx hlt).1
  have hc := (TE.c_bounds hX h41 j x hx).1
  have B := basics hX
  have hp0 : (0 : ℝ) < p := by linarith [B.p1]
  have hP : (0 : ℝ) < (p : ℝ) ^ (X.F.dist j x + X.Rj p K j) := by positivity
  have hc' : (36 / 5 : ℝ) * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) ≤
      (X.a' p K (posOf n' x) : ℝ) / (p : ℝ) ^ (X.F.dist j x + X.Rj p K j) := by
    rw [le_div_iff₀ hP]; exact hc
  have hk5 := B.k5
  have hN1 := B.Ns1
  have hY1 := B.Y1
  have hkN : 0 < Dat.k (r := r) K * (X.Ns : ℝ) := by nlinarith
  have hbig : 2 * Dat.k (r := r) K * (X.Ns : ℝ) < (36 / 5 : ℝ) * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) := by
    have h1 : (36 / 5 : ℝ) * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) ≤
        (36 / 5 : ℝ) * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) := by
      have : 0 ≤ (36 / 5 : ℝ) * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) := by positivity
      nlinarith
    have h2 : 2 * Dat.k (r := r) K * (X.Ns : ℝ) < (36 / 5 : ℝ) * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) := by
      nlinarith
    linarith
  have hpos : (0 : ℝ) < (X.Bdeg p K j (X.restr j b) x : ℝ) := by linarith
  have hpos' : 0 < X.Bdeg p K j (X.restr j b) x := by exact_mod_cast hpos
  unfold Dat.Bdeg at hpos'
  rw [if_pos hW] at hpos'
  omega
end Formalism.MainNotions.SelectionLemmas.Pf
