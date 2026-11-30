-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.sg_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:08:36.575152+00:00
-- url     : https://prove2.me/submissions/25a4b2f0-c94e-4c28-90b0-d8454bee962b

import Definitions.hex_59.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment
import Definitions.hex_c1.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopCountLowerBoundsOfOccurrence
import Theorems.hex_83.hex_72.Thm_Formalism_MainNotions_SelectionLemmas_Pf_oldest_le_row
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cf.hex_f1.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_evL
import Theorems.hex_e3.hex_eb.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_late
import Theorems.hex_45.hex_c1.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_letters_bounds
import Theorems.hex_cd.hex_eb.Thm_Formalism_MainNotions_SelectionLemmas_Pf_oldest_eq
import Theorems.hex_8a.hex_df.Thm_Formalism_MainNotions_SelectionLemmas_Pf_r_le_length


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
theorem _root_.solution (hX : X.Hyp p K) (j x : ℤ) (hx : x ∈ X.toLate j) (i : Fin r) :
    (X.sg p K j x : ℝ) * (p : ℝ) ^ X.F.dist j (X.row j x i) ≤ 2 * X.a / (Dat.k (r := r) K ^ 2 * X.Y) := by
  have hr0 : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hmem := (mem_late X j x).1 hx
  have hlen := r_le_length hX.valid j x hmem.1 hmem.2
  have hold : X.F.oldest j x ∈ X.F.letters j := by
    rw [oldest_eq]
    have h1 : (evL X.F j x).length - r < (evL X.F j x).length := by omega
    rw [List.getD_eq_getElem _ _ h1]
    exact ((mem_evL X.F j x _).1 (List.getElem_mem h1)).1
  have hle := oldest_le_row hX j x hx i
  have hdist : X.F.dist j (X.row j x i) ≤ X.F.dist j (X.F.oldest j x) := by
    unfold Frames.dist
    omega
  obtain ⟨-, -, hpos⟩ := mem_letters_bounds hold
  have hdeg := (hX.degs _ hpos).2
  have hp1 : 1 ≤ p := le_trans (by norm_num) hX.p13
  have hp : (1:ℝ) ≤ p := by exact_mod_cast hp1
  have hp0 : (0:ℝ) < p := by linarith
  have hK0 : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hkpos : (0:ℝ) < Dat.k (r := r) K := by
    unfold Dat.k
    exact_mod_cast (by omega : 0 < r + K)
  have hY := hX.Y1
  have hk : 0 < Dat.k (r := r) K ^ 2 * X.Y := by positivity
  have hpd : (0:ℝ) < (p:ℝ) ^ X.F.dist j (X.F.oldest j x) := pow_pos hp0 _
  have hBo : 0 ≤ X.Bo p j x := by
    unfold Dat.Bo
    exact div_nonneg (Nat.cast_nonneg _) hpd.le
  have hsg : (X.sg p K j x : ℝ) ≤ X.Bo p j x / (Dat.k (r := r) K ^ 2 * X.Y) := by
    unfold Dat.sg
    exact Nat.floor_le (div_nonneg hBo hk.le)
  have hpow : (p:ℝ) ^ X.F.dist j (X.row j x i) ≤ (p:ℝ) ^ X.F.dist j (X.F.oldest j x) :=
    pow_le_pow_right₀ hp hdist
  calc (X.sg p K j x : ℝ) * (p:ℝ) ^ X.F.dist j (X.row j x i)
      ≤ X.Bo p j x / (Dat.k (r := r) K ^ 2 * X.Y) * (p:ℝ) ^ X.F.dist j (X.F.oldest j x) :=
        mul_le_mul hsg hpow (by positivity) (div_nonneg hBo hk.le)
    _ = (X.deg (posOf n' (X.F.oldest j x)) : ℝ) / (Dat.k (r := r) K ^ 2 * X.Y) := by
        unfold Dat.Bo
        field_simp
    _ ≤ 2 * X.a / (Dat.k (r := r) K ^ 2 * X.Y) := by
        gcongr
end Formalism.MainNotions.SelectionLemmas.Pf
