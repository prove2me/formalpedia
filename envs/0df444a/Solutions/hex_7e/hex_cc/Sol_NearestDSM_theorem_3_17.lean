-- Prove2me | solution 1 for NearestDSM.theorem_3_17
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-15T23:15:47.555493+00:00
-- url     : https://prove2.me/submissions/a8025990-7436-486e-bc8a-ed0124e5ed77

import Mathlib
import Definitions.hex_f3.hex_8e.Def_NearestDSM_solSet
import Definitions.hex_d5.hex_04.Def_NearestDSM_IsVertexSelector
import Definitions.hex_50.hex_74.Def_NearestDSM_newtonStep
import Theorems.hex_26.hex_84.Thm_NearestDSM_theorem_1_1
import Theorems.hex_38.hex_c2.Thm_NearestDSM_lemma_3_3
import Theorems.hex_4d.hex_7b.Thm_NearestDSM_theorem_3_9
import Theorems.hex_68.hex_51.Thm_NearestDSM_corollary_3_11
import Theorems.hex_53.hex_5b.Thm_NearestDSM_lemma_3_12
import Theorems.hex_0b.hex_3f.Thm_NearestDSM_lemma_3_16
open Filter Topology Matrix NearestDSM
private lemma tA_mul {n : ℕ} (w : Dual n) (a b : Fin (n + 1)) :
    ((Amat n)ᵀ *ᵥ WithLp.ofLp w) (a, b) = w (Sum.inl b) + ∑ r : Fin n, (if a = Fin.castSucc r then (1 : ℝ) else 0) * w (Sum.inr r) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type, Amat, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]; rw [show (∑ j : Fin (n + 1), (if b = j then (1 : ℝ) else 0) * w (Sum.inl j)) = w (Sum.inl b) by simp [ite_mul]]
private lemma tA_last {n : ℕ} (w : Dual n) (b : Fin (n + 1)) : ((Amat n)ᵀ *ᵥ WithLp.ofLp w) (Fin.last n, b) = w (Sum.inl b) := by rw [tA_mul]; simp [(Fin.castSucc_lt_last _).ne']
private lemma tA_cast {n : ℕ} (w : Dual n) (i : Fin n) (b : Fin (n + 1)) : ((Amat n)ᵀ *ᵥ WithLp.ofLp w) (Fin.castSucc i, b) = w (Sum.inl b) + w (Sum.inr i) := by rw [tA_mul]; simp [Fin.castSucc_inj, ite_mul]
private lemma solSet_props {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (solSet Xh).Nonempty ∧ Convex ℝ (solSet Xh) ∧ IsCompact (solSet Xh) := by
  obtain ⟨⟨X, hX, _⟩, hiff⟩ := theorem_1_1 Xh; obtain ⟨y0, _, hy0_F⟩ := (hiff X).mp hX
  obtain ⟨yt, hSolEq⟩ := lemma_3_3 Xh
  have hFyt : Fres Xh yt = 0 := show yt ∈ solSet Xh from hSolEq ▸ (rfl : yt ∈ equivClass Xh yt)
  have hXyt := ((hiff (Xmat Xh yt)).mpr ⟨yt, rfl, hFyt⟩).1
  obtain ⟨m, g, h, hPoly⟩ := (theorem_3_9 Xh yt).2
  have hconv : Convex ℝ (solSet Xh) := by
    rw [hSolEq, hPoly]; intro x hx y hy a b ha hb hab i; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a * inner ℝ (g i) x + b * inner ℝ (g i) y ≤ a * h i + b * h i := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
      _ = h i := by linear_combination hab * h i
  have hclosed : IsClosed (solSet Xh) := by
    rw [hSolEq, hPoly, show {y : Dual n | ∀ i : Fin m, inner ℝ (g i) y ≤ h i} = ⋂ i, {y | inner ℝ (g i) y ≤ h i} by ext; simp]; exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hbdd : Bornology.IsBounded (solSet Xh) := by
    rw [isBounded_iff_forall_norm_le]; set Xm := Xmat Xh yt; let B : ℝ := ∑ p : Fin (n + 1) × Fin (n + 1), (|Xh p.1 p.2| + Xm p.1 p.2)
    have hXm_nn := (mem_doublyStochastic_iff_sum.mp hXyt).1
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun p _ => add_nonneg (abs_nonneg _) (hXm_nn p.1 p.2)
    have hle_B (a b) : |Xh a b| + Xm a b ≤ B := Finset.single_le_sum (f := fun p : Fin (n + 1) × Fin (n + 1) => |Xh p.1 p.2| + Xm p.1 p.2) (fun p _ => add_nonneg (abs_nonneg _) (hXm_nn p.1 p.2)) (Finset.mem_univ (a, b))
    have hrow (a) : ∃ b, 0 < Xm a b := by by_contra! h0; linarith [Finset.sum_nonpos (s := Finset.univ) fun b _ => h0 b, (mem_doublyStochastic_iff_sum.mp hXyt).2.1 a]
    have hcol (b) : ∃ a, 0 < Xm a b := by by_contra! h0; linarith [Finset.sum_nonpos (s := Finset.univ) fun a _ => h0 a, (mem_doublyStochastic_iff_sum.mp hXyt).2.2 b]
    refine ⟨Real.sqrt (∑ _ : Fin (n + 1) ⊕ Fin n, (3 * B) ^ 2), fun y hy => ?_⟩
    have hXeq : Xmat Xh y = Xm := show y ∈ equivClass Xh yt from hSolEq ▸ hy
    have hup (a b) : ((Amat n)ᵀ *ᵥ WithLp.ofLp y) (a, b) ≤ B := by have h1 : Ymat Xh y a b ≤ Xm a b := hXeq ▸ le_max_left _ _; rw [Ymat] at h1; linarith [neg_abs_le (Xh a b), hle_B a b]
    have hlo {a b} (hp : 0 < Xm a b) : -B ≤ ((Amat n)ᵀ *ᵥ WithLp.ofLp y) (a, b) := by
      have h1 : Ymat Xh y a b = Xm a b := by
        have := congrFun (congrFun hXeq a) b; rcases le_total 0 (Ymat Xh y a b) with hnn | hnp
        · rwa [Xmat, max_eq_left hnn] at this
        · rw [Xmat, max_eq_right hnp] at this; linarith
      rw [Ymat] at h1; linarith [le_abs_self (Xh a b), hXm_nn a b, hle_B a b]
    have hcol_up (b) : y (Sum.inl b) ≤ B := by simpa [tA_last] using hup (Fin.last n) b
    obtain ⟨b0, hb0⟩ := hrow (Fin.last n); have hb0_lo : -B ≤ y (Sum.inl b0) := by simpa [tA_last] using hlo hb0
    have hrow_bd (i : Fin n) : |y (Sum.inr i)| ≤ 2 * B := by
      have h1 := hup (Fin.castSucc i) b0; rw [tA_cast] at h1; obtain ⟨b1, hb1⟩ := hrow (Fin.castSucc i); have h2 := hlo hb1; rw [tA_cast] at h2; exact abs_le.mpr ⟨by linarith [hcol_up b1], by linarith⟩
    rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_); rw [Real.norm_eq_abs, sq_abs]; refine sq_le_sq.mpr ?_; rw [abs_of_nonneg (mul_nonneg (by norm_num) hB_nn)]
    rcases k with b | i
    · obtain ⟨a1, ha1⟩ := hcol b; rcases (@Fin.lastCases n (fun x => x = Fin.last n ∨ ∃ i : Fin n, x = Fin.castSucc i) (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) a1) with rfl | ⟨i, rfl⟩
      · have h2 := hlo ha1; rw [tA_last] at h2; exact abs_le.mpr ⟨by linarith [hB_nn], by linarith [hcol_up b, hB_nn]⟩
      · have h2 := hlo ha1; rw [tA_cast] at h2; exact abs_le.mpr ⟨by linarith [(abs_le.mp (hrow_bd i)).2, hB_nn], by linarith [hcol_up b, hB_nn]⟩
    · exact (hrow_bd i).trans (by linarith [hB_nn])
  exact ⟨⟨y0, hy0_F⟩, hconv, Metric.isCompact_of_isClosed_isBounded hclosed hbdd⟩
private lemma finite_extremePoints_solSet {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (Set.extremePoints ℝ (solSet Xh)).Finite := by
  classical obtain ⟨yt, hSolEq⟩ := lemma_3_3 Xh; rw [hSolEq]
  refine Set.Finite.of_injOn (f := fun y (p : Fin (n + 1) × Fin (n + 1)) => decide (0 ≤ Ymat Xh y p.1 p.2)) (Set.mapsTo_univ _ _) (fun y1 hy1 y2 hy2 hdec => ?_) Set.finite_univ
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun a b => if 0 ≤ Ymat Xh y1 a b then 1 else 0
  have hdet : (Vmat M).det ≠ 0 := (corollary_3_11 Xh yt y1 hy1).2 M ⟨fun a b => ⟨fun h => if_pos h.le, fun h => by simp [M, h], fun h => if_neg h.not_ge⟩, fun a b h => if_pos h⟩
  have hdiag : Matrix.diagonal (fun p : Fin (n + 1) × Fin (n + 1) => M p.1 p.2) *ᵥ ((Amat n)ᵀ *ᵥ WithLp.ofLp (y1 - y2)) = 0 := by
    ext ⟨a, b⟩; rw [Matrix.mulVec_diagonal, Pi.zero_apply]
    by_cases h1 : 0 ≤ Ymat Xh y1 a b
    · have h2 : 0 ≤ Ymat Xh y2 a b := of_decide_eq_true ((congrFun hdec (a, b)).symm.trans (decide_eq_true h1))
      have hXab := congrFun (congrFun (hy1.1.trans hy2.1.symm) a) b
      rw [Xmat, Xmat, max_eq_left h1, max_eq_left h2, Ymat, Ymat] at hXab
      have hmul : ((Amat n)ᵀ *ᵥ WithLp.ofLp (y1 - y2)) (a, b) = 0 := by rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]; linarith
      rw [hmul, mul_zero]
    · simp [M, h1]
  have h0 := congrArg ((Vmat M)⁻¹ *ᵥ ·) (show Vmat M *ᵥ WithLp.ofLp (y1 - y2) = 0 by rw [Vmat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_zero])
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec, Matrix.mulVec_zero] at h0; exact sub_eq_zero.mp (WithLp.ofLp_injective _ h0)
private lemma exists_ball_fres_exact {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (zs : Dual n) :
    ∃ ρ > (0 : ℝ), ∀ z ∈ Metric.ball zs ρ, Fres Xh z - Fres Xh zs = WithLp.toLp 2 (Vmat (Mmax Xh z) *ᵥ WithLp.ofLp (z - zs)) := by
  classical let S : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ.filter fun p => Ymat Xh zs p.1 p.2 ≠ 0
  have hρ : ∃ ρ > (0 : ℝ), ∀ z ∈ Metric.ball zs ρ, ∀ a b, Ymat Xh zs a b ≠ 0 → |Ymat Xh z a b - Ymat Xh zs a b| < |Ymat Xh zs a b| := by
    by_cases hS : S.Nonempty
    · refine ⟨(S.inf' hS fun p => |Ymat Xh zs p.1 p.2|) / 2, half_pos ((Finset.lt_inf'_iff hS).mpr fun p hp => abs_pos.mpr (Finset.mem_filter.mp hp).2), fun z hz a b hnz => ?_⟩
      have hmem : (a, b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩; have hm := Finset.inf'_le (fun p : Fin (n + 1) × Fin (n + 1) => |Ymat Xh zs p.1 p.2|) hmem
      have hlt : ‖z - zs‖ < (S.inf' hS fun p => |Ymat Xh zs p.1 p.2|) / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hbd : |Ymat Xh z a b - Ymat Xh zs a b| ≤ 2 * ‖z - zs‖ := by
        rw [show Ymat Xh z a b - Ymat Xh zs a b = ((Amat n)ᵀ *ᵥ WithLp.ofLp (z - zs)) (a, b) by simp [Ymat, Matrix.mulVec_sub]]
        rcases (@Fin.lastCases n (fun x => x = Fin.last n ∨ ∃ i : Fin n, x = Fin.castSucc i) (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) a) with rfl | ⟨i, rfl⟩
        · rw [tA_last]; linarith [PiLp.norm_apply_le (z - zs) (Sum.inl b), Real.norm_eq_abs ((z - zs) (Sum.inl b)), norm_nonneg (z - zs)]
        · rw [tA_cast]; linarith [abs_add_le ((z - zs) (Sum.inl b)) ((z - zs) (Sum.inr i)), PiLp.norm_apply_le (z - zs) (Sum.inl b), PiLp.norm_apply_le (z - zs) (Sum.inr i), Real.norm_eq_abs ((z - zs) (Sum.inl b)), Real.norm_eq_abs ((z - zs) (Sum.inr i))]
      linarith
    · exact ⟨1, zero_lt_one, fun _ _ a b hnz => False.elim (hS ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩⟩)⟩
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ := hρ; refine ⟨ρ, hρ_pos, fun z hz => ?_⟩
  have hvec : (fun p : Fin (n + 1) × Fin (n + 1) => Xmat Xh z p.1 p.2 - Xmat Xh zs p.1 p.2) = Matrix.diagonal (fun p : Fin (n + 1) × Fin (n + 1) => Mmax Xh z p.1 p.2) *ᵥ ((Amat n)ᵀ *ᵥ WithLp.ofLp (z - zs)) := by
    ext ⟨a, b⟩; rw [Matrix.mulVec_diagonal, show ((Amat n)ᵀ *ᵥ WithLp.ofLp (z - zs)) (a, b) = Ymat Xh z a b - Ymat Xh zs a b by simp [Ymat, Matrix.mulVec_sub]]
    rcases lt_trichotomy (Ymat Xh zs a b) 0 with hneg | hzero | hpos
    · have hz_neg : Ymat Xh z a b < 0 := by linarith [(abs_lt.mp (abs_of_neg hneg ▸ hρ_lt z hz a b hneg.ne)).2]
      simp [Xmat, Mmax, hz_neg.le, hneg.le, not_le.mpr hz_neg]
    · simp only [Xmat, Mmax, hzero, max_self, sub_zero]; by_cases hnn : 0 ≤ Ymat Xh z a b; { simp [hnn] }; { simp [hnn, (not_le.mp hnn).le] }
    · have hz_pos : 0 < Ymat Xh z a b := by linarith [(abs_lt.mp (abs_of_pos hpos ▸ hρ_lt z hz a b hpos.ne')).1]
      simp [Xmat, Mmax, hz_pos.le, hpos.le]
  apply WithLp.ofLp_injective; change (Amat n *ᵥ (fun p => Xmat Xh z p.1 p.2) - 1) - (Amat n *ᵥ (fun p => Xmat Xh zs p.1 p.2) - 1) = Vmat (Mmax Xh z) *ᵥ WithLp.ofLp (z - zs); rw [sub_sub_sub_cancel_right, ← Matrix.mulVec_sub, Vmat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hvec]; rfl
theorem solution (n : ℕ) (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ((solSet Xh).Nonempty ∧ Convex ℝ (solSet Xh) ∧ IsCompact (solSet Xh)) ∧
      ∃ ε > (0 : ℝ), ∀ σ : Dual n → Dual n, IsVertexSelector Xh σ →
        ∀ y : ℕ → Dual n, (∀ k, y (k + 1) = newtonStep Xh σ (y k)) →
          Metric.infDist (y 0) (solSet Xh) < ε →
            ∃ ybar ∈ solSet Xh, Tendsto y atTop (𝓝 ybar) ∧ ∃ M > (0 : ℝ), ∀ᶠ k in atTop, ‖y (k + 1) - ybar‖ ≤ M * ‖y k - ybar‖ ^ 2 := by
  classical refine ⟨solSet_props Xh, ?_⟩
  obtain ⟨yt, hSolEq⟩ := lemma_3_3 Xh; have hFyt : Fres Xh yt = 0 := show yt ∈ solSet Xh from hSolEq ▸ (rfl : yt ∈ equivClass Xh yt)
  have hE_fin := finite_extremePoints_solSet Xh; have hE_ne : (Set.extremePoints ℝ (solSet Xh)).Nonempty := hSolEq ▸ lemma_3_12 Xh yt
  let Ef := hE_fin.toFinset; have hEf_ne : Ef.Nonempty := let ⟨v, hv⟩ := hE_ne; ⟨v, hE_fin.mem_toFinset.mpr hv⟩
  choose ρ hρ_pos hρ_ball using fun v : Dual n => exists_ball_fres_exact Xh v
  let ρMin : ℝ := Ef.inf' hEf_ne ρ; have hρMin_pos : 0 < ρMin := (Finset.lt_inf'_iff hEf_ne).mpr fun v _ => hρ_pos v
  obtain ⟨ε₀, hε₀_pos, κ, hκ_pos, hprox⟩ := lemma_3_16 Xh yt hFyt
  refine ⟨min ε₀ (ρMin / κ), lt_min hε₀_pos (div_pos hρMin_pos hκ_pos), fun σ hσ y hy_rec hy0 => ?_⟩
  have hy1_sol : y 1 ∈ solSet Xh := by
    rw [hy_rec 0]; by_cases hFy0 : Fres Xh (y 0) = 0
    · simp only [newtonStep, if_pos hFy0]; exact hFy0
    · have hdist_ext : Metric.infDist (σ (y 0)) (Set.extremePoints ℝ (solSet Xh)) < κ * min ε₀ (ρMin / κ) := by
        rw [hSolEq]; exact (hprox (min ε₀ (ρMin / κ)) (lt_min hε₀_pos (div_pos hρMin_pos hκ_pos)) (min_le_left _ _) (y 0) (hSolEq ▸ hy0)).2 (σ (y 0)) (hσ (y 0))
      have hdist_lt : Metric.infDist (σ (y 0)) (Set.extremePoints ℝ (solSet Xh)) < ρMin :=
        hdist_ext.trans_le (by calc κ * min ε₀ (ρMin / κ) ≤ κ * (ρMin / κ) := mul_le_mul_of_nonneg_left (min_le_right _ _) hκ_pos.le
          _ = ρMin := mul_div_cancel₀ _ hκ_pos.ne')
      obtain ⟨zs, hzs_ext, hdist_eq⟩ := hE_fin.isCompact.exists_infDist_eq_dist hE_ne (σ (y 0))
      have hex := hρ_ball zs (σ (y 0)) (Metric.mem_ball.mpr ((hdist_eq.symm.trans_lt hdist_lt).trans_le (Finset.inf'_le ρ (hE_fin.mem_toFinset.mpr hzs_ext))))
      rw [show Fres Xh zs = 0 from hzs_ext.1, sub_zero] at hex
      have hdet : (Vmat (Mmax Xh (σ (y 0)))).det ≠ 0 := (corollary_3_11 Xh (y 0) (σ (y 0)) (hσ (y 0))).2 _ ⟨fun a b => ⟨fun h => if_pos h.le, fun h => by simp [Mmax, h], fun h => if_neg h.not_ge⟩, fun a b h => if_pos h⟩
      have hmul : (Vmat (Mmax Xh (σ (y 0))))⁻¹ *ᵥ WithLp.ofLp (Fres Xh (σ (y 0))) = WithLp.ofLp (σ (y 0) - zs) := by rw [hex, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
      exact (show newtonStep Xh σ (y 0) = zs by rw [newtonStep, if_neg hFy0, hmul, WithLp.toLp_ofLp, sub_sub_cancel]) ▸ hzs_ext.1
  have hconst : ∀ k ≥ 1, y k = y 1 := fun k hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; induction m with
    | zero => rfl
    | succ m ih => rw [show m + 1 + 1 = (m + 1) + 1 from rfl, hy_rec, ih (Nat.le_add_left 1 m), newtonStep, if_pos (show Fres Xh (y 1) = 0 from hy1_sol)]
  refine ⟨y 1, hy1_sol, tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (eventually_atTop.mpr ⟨1, hconst⟩)), 1, zero_lt_one, eventually_atTop.mpr ⟨1, fun k hk => ?_⟩⟩; rw [hconst (k + 1) (Nat.le_add_left 1 k), sub_self, norm_zero, one_mul]; exact sq_nonneg _
