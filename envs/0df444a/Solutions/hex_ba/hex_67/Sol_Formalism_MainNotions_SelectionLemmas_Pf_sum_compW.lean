-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.sum_compW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:29:24.712157+00:00
-- url     : https://prove2.me/submissions/5abdcd5f-dc2b-4a33-9779-55e211c70c05

import Definitions.hex_f3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Theorems.hex_a4.hex_f8.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_PzQc
import Theorems.hex_ae.hex_62.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_aP
import Theorems.hex_31.hex_08.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sumBin_eq
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_M_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_e9.hex_06.Thm_Formalism_MainNotions_SelectionLemmas_Pf_basics
import Theorems.hex_65.hex_39.Thm_Formalism_MainNotions_SelectionLemmas_Pf_choose_add_mul_one_sub_le_pow_mul_choose_add
import Theorems.hex_77.hex_06.Thm_Formalism_MainNotions_SelectionLemmas_Pf_eFr_strictMono
import Theorems.hex_4d.hex_49.Thm_Formalism_MainNotions_SelectionLemmas_Pf_fr_zero_le
import Theorems.hex_ae.hex_1a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_natDiv_gt
import Theorems.hex_5f.hex_50.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_fr_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hX : X.Hyp p K) (hLa : (1088 : ℝ) ≤ X.CLa) (hk : (1088 : ℝ) ≤ X.Ck) (j : ℤ) (i : Fin r) :
    sumBin r K (X.a' p K (posOf n' (X.F.fr j i.val))) * (1 - 1 / X.Y) ≤
    (((X.Pz p K j (X.F.fr j i.val) * X.Qc p K j : ℕ) : ℝ)) ^ (r + K - 1) *
      sumBin r K ((X.Bw p K (j + 1) (X.F.fr j i.val) - (X.m0 K : ℤ)).toNat) := by
  classical
  have B := basics hX
  have hk0 : (0 : ℝ) < Dat.k (r := r) K := by linarith [B.k5]
  have hY0 : (0 : ℝ) < X.Y := by linarith [B.Y1]
  have hu : 0 < Dat.k (r := r) K * X.Y := by positivity
  have hrr : r - 1 < r := Nat.sub_lt (NeZero.pos r) Nat.one_pos
  have hvle : X.F.fr j i.val ≤ X.F.fr j (r - 1) := sum_fr_le hX.valid j i.val (r - 1) (by have := i.isLt; omega) hrr
  have hvlet : X.F.fr j i.val ∈ X.F.letters (j + 1) := by
    unfold Frames.letters
    rw [Finset.mem_filter, Finset.mem_Icc, add_sub_cancel_right]
    refine ⟨⟨fr_zero_le hX.valid j i.val i.isLt, ?_⟩, (hX.valid.2.2.2.2.1 j i.val i.isLt).1⟩
    exact hvle.trans (eFr_strictMono hX.valid (by omega : j < j + 1)).le
  rw [sum_PzQc hX j _ hvle]
  have hn := sum_aP hX hLa hk (j + 1) _ hvlet
  set v := X.F.fr j i.val
  set P' : ℕ := p ^ (X.F.dist (j + 1) v + X.Rj p K (j + 1)) with hP'
  set n : ℕ := X.a' p K (posOf n' v) with hnn
  have hP'0 : 0 < P' := pow_pos hX.prime.pos _
  have hP'r : (0 : ℝ) < (P' : ℝ) := by exact_mod_cast hP'0
  have hP'1 : (1 : ℝ) ≤ (P' : ℝ) := by exact_mod_cast hP'0
  have hn' : (36 / 5 : ℝ) * (X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) * (P' : ℝ)) ≤ (n : ℝ) := by
    rw [hP']; push_cast; exact hn
  set Bn : ℕ := (X.Bw p K (j + 1) v - (X.m0 K : ℤ)).toNat with hBn
  have hB1 : ((X.Bw p K (j + 1) v - (X.m0 K : ℤ) : ℤ) : ℝ) ≤ (Bn : ℝ) := by
    exact_mod_cast Int.self_le_toNat _
  have hB2 : ((X.Bw p K (j + 1) v - (X.m0 K : ℤ) : ℤ) : ℝ) =
      ((n / P' : ℕ) : ℝ) - (Dat.k (r := r) K + r + 1) - (Dat.k (r := r) K * X.Ns + 1) := by
    have hBw : X.Bw p K (j + 1) v = ((n / P' : ℕ) : ℤ) - ((r + K + r + 1 : ℕ) : ℤ) := rfl
    rw [hBw]
    unfold Dat.m0 Dat.k
    generalize n / P' = q
    push_cast
    ring
  have hdiv := natDiv_gt n P' hP'0
  have hrk := B.rk
  have hc : Dat.k (r := r) K + r + 3 + Dat.k (r := r) K * X.Ns ≤ 4 * (Dat.k (r := r) K * X.Ns) := by
    have : Dat.k (r := r) K ≤ Dat.k (r := r) K * X.Ns := le_mul_of_one_le_right hk0.le B.Ns1
    linarith [B.k5]
  have hPB : (n : ℝ) - 4 * (Dat.k (r := r) K * X.Ns) * P' ≤ (P' : ℝ) * Bn := by
    have h1 : (n : ℝ) / P' - 1 - (Dat.k (r := r) K + r + 1) - (Dat.k (r := r) K * X.Ns + 1) ≤ (Bn : ℝ) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hP'r.le
    have h3 : (P' : ℝ) * ((n : ℝ) / P') = n := by field_simp
    have h4 := mul_le_mul_of_nonneg_right hc hP'r.le
    nlinarith
  set θ : ℝ := 1 / (Dat.k (r := r) K * X.Y) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hu]
    nlinarith [B.k5, B.Y1]
  have key : 4 * (Dat.k (r := r) K * X.Ns) * P' ≤ θ * n := by
    rw [hθ, div_mul_eq_mul_div, one_mul, le_div_iff₀ hu]
    have : 4 * (Dat.k (r := r) K * X.Ns) * P' * (Dat.k (r := r) K * X.Y) =
        4 * (X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) * (P' : ℝ)) := by ring
    rw [this]
    have h0 : 0 ≤ X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) * (P' : ℝ) := by
      have := B.Ns1; positivity
    linarith
  have hcmp := choose_add_mul_one_sub_le_pow_mul_choose_add Bn n (r + K - 1) (P' : ℝ) θ hθ1 (fun l _ => by
    have hl : (0 : ℝ) ≤ θ * (1 + l) := by positivity
    have hl2 : (1 : ℝ) + l ≤ (P' : ℝ) * (1 + l) := le_mul_of_one_le_left (by positivity) hP'1
    calc ((n : ℝ) + 1 + l) * (1 - θ) = (n : ℝ) + 1 + l - θ * n - θ * (1 + l) := by ring
      _ ≤ (P' : ℝ) * Bn + (P' : ℝ) * (1 + l) := by linarith
      _ = (P' : ℝ) * ((Bn : ℝ) + 1 + l) := by ring)
  rw [sumBin_eq, sumBin_eq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hcmp
  have hM := sum_M_le (r := r) (K := K)
  have : ((r + K - 1 : ℕ) : ℝ) * θ ≤ 1 / X.Y := by
    calc ((r + K - 1 : ℕ) : ℝ) * θ ≤ Dat.k (r := r) K * θ := mul_le_mul_of_nonneg_right hM hθ0
      _ = 1 / X.Y := by rw [hθ]; field_simp
  linarith
end Formalism.MainNotions.SelectionLemmas.Pf
