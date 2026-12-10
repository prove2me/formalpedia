-- Prove2me | solution 1 for DoubleCorrRME.lemma_5_17
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-10T00:17:50.315861+00:00
-- url     : https://prove2.me/submissions/226d9aa0-8109-403d-b609-b7f0c8ea56dc

import Definitions.hex_e5.hex_fb.Def_DoubleCorrRME_Stability
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Definitions.hex_fb.hex_79.Def_DoubleCorrRME_Filter
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Fold
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Basic

-- CGFollowupRobustMomentOp
section ReplayedModule0
open DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_outer_inner {d : ℕ} (a u v : Vec d) :
    inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) (outer a) v) =
      inner ℝ u a * inner ℝ v a := by
  rw [Matrix.inner_toEuclideanCLM,outer,Matrix.vecMulVec_mulVec,dotProduct_smul]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,op_smul_eq_smul,smul_eq_mul]
  rw [dotProduct_comm u a]
  ring

theorem cg_robust_moment_op_le {ι : Type*} {d : ℕ}
    (z : ι → Vec d) (T : Finset ι) (μ : Vec d) (B : ℝ) (B0 : 0 ≤ B)
    (bound : ∀ u : Vec d, ‖u‖ = 1 →
      (T.card : ℝ)⁻¹ * ∑ i ∈ T, (inner ℝ u (z i - μ))^2 ≤ B) :
    HighDimProb.QuadraticForms.opNorm (momentOn z T μ) ≤ B := by
  classical
  unfold HighDimProb.QuadraticForms.opNorm
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le B0
  intro u v hu hv
  change inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (momentOn z T μ) u) v ≤ B
  rw [real_inner_comm]
  unfold momentOn
  simp only [map_smul,map_sum,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    real_inner_smul_right,inner_sum,cg_robust_outer_inner]
  let b := (T.card : ℝ)⁻¹
  have b0 : 0 ≤ b := by dsimp [b]; positivity
  let su := ∑ x ∈ T, (inner ℝ u (z x - μ))^2
  let sv := ∑ x ∈ T, (inner ℝ v (z x - μ))^2
  have su0 : 0 ≤ su := by dsimp [su]; positivity
  have sv0 : 0 ≤ sv := by dsimp [sv]; positivity
  have U : b * su ≤ B := bound u hu
  have V : b * sv ≤ B := bound v hv
  calc
    _ ≤ b * (Real.sqrt sv * Real.sqrt su) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt T _ _) b0
    _ = Real.sqrt (b * sv) * Real.sqrt (b * su) := by
      rw [Real.sqrt_mul b0,Real.sqrt_mul b0]
      calc
        _ = (Real.sqrt b)^2 * (Real.sqrt sv * Real.sqrt su) := by rw [Real.sq_sqrt b0]
        _ = _ := by ring
    _ ≤ Real.sqrt B * Real.sqrt B := by
      exact mul_le_mul (Real.sqrt_le_sqrt V) (Real.sqrt_le_sqrt U) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = B := Real.mul_self_sqrt B0

theorem cg_robust_norm_le_unit_test {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (B : ℝ) (B0 : 0 ≤ B) (h : ∀ u : E, ‖u‖ = 1 → inner ℝ u x ≤ B) :
    ‖x‖ ≤ B := by
  by_cases z : x = 0
  · simpa [z] using B0
  have xp : 0 < ‖x‖ := norm_pos_iff.mpr z
  let u := ‖x‖⁻¹ • x
  have uu : ‖u‖ = 1 := by simp [u,norm_smul,inv_mul_cancel₀ xp.ne']
  have v := h u uu
  dsimp [u] at v
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq] at v
  rwa [show ‖x‖⁻¹ * ‖x‖^2 = ‖x‖ by field_simp] at v

theorem cg_robust_meanOn_abs_test {ι : Type*} {d : ℕ}
    (z : ι → Vec d) (T : Finset ι) (ht : T.Nonempty) (μ : Vec d) (B : ℝ) (B0 : 0 ≤ B)
    (bound : ∀ u : Vec d, ‖u‖ = 1 →
      (T.card : ℝ)⁻¹ * ∑ i ∈ T, |inner ℝ u (z i - μ)| ≤ B) :
    ‖meanOn z T - μ‖ ≤ B := by
  apply cg_robust_norm_le_unit_test _ B B0
  intro u hu
  have C : (T.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ht)
  have D : ∑ i ∈ T, (z i - μ) = (∑ i ∈ T, z i) - (T.card : ℝ) • μ := by
    simp [Finset.sum_sub_distrib,Finset.sum_const,Nat.cast_smul_eq_nsmul]
  have E : meanOn z T - μ = (T.card : ℝ)⁻¹ • ∑ i ∈ T, (z i - μ) := by
    rw [D,smul_sub,smul_smul,inv_mul_cancel₀ C,one_smul]; rfl
  rw [E,real_inner_smul_right,inner_sum]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => le_abs_self _)) (by positivity)).trans (bound u hu)

theorem cg_robust_opNorm_sub_scalar_id {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (Lshift : ℝ) :
    HighDimProb.QuadraticForms.opNorm (A - Lshift • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤
      HighDimProb.QuadraticForms.opNorm A + |Lshift| := by
  unfold HighDimProb.QuadraticForms.opNorm
  rw [map_sub,map_smul,map_one]
  refine (norm_sub_le _ _).trans (add_le_add (le_refl _) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Vec d))
    (abs_nonneg _)).trans_eq (mul_one _)

end CondGeoVerif.Supplement
end ReplayedModule0

-- CGFollowupRobustPooledMoments
section ReplayedModule1
open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_sq_center_le {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (c : ℝ) (hc : (Fintype.card ι : ℝ) * c = ∑ i, x i) :
    ∑ i, (x i - c)^2 ≤ ∑ i, (x i)^2 := by
  classical
  calc
    _ = ∑ i, ((x i)^2 - (2*c)*x i + c^2) := by
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = (∑ i, (x i)^2) - (2*c)*(∑ i, x i) + (Fintype.card ι : ℝ)*c^2 := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := by
      rw [← hc]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)) (sq_nonneg c)]

theorem cg_robust_momentOn_re_test {ι : Type*} {d : ℕ}
    (z : ι → Vec d) (I : Finset ι) (μ u : Vec d) :
    inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) (momentOn z I μ) u) =
      (I.card : ℝ)⁻¹ * ∑ i ∈ I, (inner ℝ u (z i - μ))^2 := by
  simp only [momentOn,map_smul,map_sum,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    real_inner_smul_right,inner_sum,cg_robust_outer_inner,pow_two]

theorem cg_robust_stable_full_second {ι : Type*} {d : ℕ}
    (z : ι → Vec d) (I : Finset ι) (μ : Vec d) (e Δ : ℝ)
    (Ipos : I.Nonempty) (ep : 0 ≤ e)
    (S : IsStable z I e Δ μ 1) (u : Vec d) :
    (I.card : ℝ)⁻¹ * ∑ i ∈ I, (inner ℝ u (z i - μ))^2 ≤
      (1+Δ^2/e) * ‖u‖^2 := by
  have B : (1-e)*(I.card : ℝ) ≤ I.card := by
    nlinarith [mul_nonneg ep (Nat.cast_nonneg (α:=ℝ) I.card)]
  have Sc := (S I (Subset.rfl) Ipos B).2
  let L : Vec d →L[ℝ] Vec d := Matrix.toEuclideanCLM (𝕜 := ℝ) (momentOn z I μ - 1)
  have Ln : ‖L‖ ≤ Δ^2/e := Sc
  have hL : inner ℝ u (L u) ≤ (Δ^2/e)*‖u‖^2 := by
    calc
      _ ≤ ‖u‖*‖L u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖*(‖L‖*‖u‖) := mul_le_mul_of_nonneg_left (L.le_opNorm u) (norm_nonneg _)
      _ = ‖L‖*‖u‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right Ln (sq_nonneg _)
  have E : L u = Matrix.toEuclideanCLM (𝕜 := ℝ) (momentOn z I μ) u - u := by
    simp [L,map_sub,map_one,ContinuousLinearMap.one_def]
  rw [E,inner_sub_right,cg_robust_momentOn_re_test,real_inner_self_eq_norm_sq] at hL
  linarith

open Classical in
theorem cg_robust_pooled_centered_truncation {ι : Type*} [Fintype ι] [Nonempty ι]
    {d : ℕ} (z : ι → Vec d) (I : Finset ι) (μ : Vec d) (e Δ : ℝ)
    (Ipos : I.Nonempty) (ep : 0 ≤ e)
    (S : IsStable z I e Δ μ 1) :
    let t := fun k => if k ∈ I then z k else μ
    let a := (Fintype.card ι : ℝ)⁻¹ • ∑ k, t k
    (∑ k, (t k-a) = 0) ∧
    ∀ u : Vec d, (Fintype.card ι : ℝ)⁻¹ * ∑ k, (inner ℝ u (t k-a))^2 ≤
      (1+Δ^2/e)*‖u‖^2 := by
  classical
  dsimp only
  let t := fun k => if k ∈ I then z k else μ
  let a := (Fintype.card ι : ℝ)⁻¹ • ∑ k, t k
  change (∑ k, (t k-a) = 0) ∧ ∀ u : Vec d, _ 
  have C : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have Ci : 0 < (I.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr Ipos)
  have center : ∑ k, (t k-a) = 0 := by
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,a]
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ C.ne',one_smul,sub_self]
  refine ⟨center,?_⟩
  intro u
  let x := fun k => inner ℝ u (t k-μ)
  let c := inner ℝ u (a-μ)
  have xc : ∀ k, x k - c = inner ℝ u (t k-a) := by
    intro k; dsimp [x,c]; simp [inner_sub_right]
  have hc : (Fintype.card ι : ℝ)*c = ∑ k,x k := by
    simp only [c,x,inner_sub_right,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,a,real_inner_smul_right,inner_sum]
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ C.ne',one_mul]
  have X := cg_robust_sq_center_le x c hc
  simp only [xc] at X
  have X0 : (∑ k,x k^2) = ∑ k ∈ I,(inner ℝ u (z k-μ))^2 := by
    simp only [x,t,ite_sub,sub_self]
    simp_rw [apply_ite (inner ℝ u),inner_zero_right,ite_pow,zero_pow (by decide : (2:ℕ)≠0)]
    rw [← Finset.sum_filter]
    congr 1; ext k; simp
  rw [X0] at X
  have B0 : 0 ≤ (1+Δ^2/e)*‖u‖^2 := by positivity
  have L := cg_robust_stable_full_second z I μ e Δ Ipos ep S u
  have Ic : (I.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ I
  rw [inv_mul_eq_div,div_le_iff₀ Ci] at L
  rw [inv_mul_eq_div,div_le_iff₀ C]
  exact X.trans (L.trans (mul_le_mul_of_nonneg_left Ic B0))

end CondGeoVerif.Supplement
end ReplayedModule1

-- CGFollowupRobustPerturbCount
section ReplayedModule2
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

/-- Clean-user mismatches after truncation are accounted for by original
corruptions plus the reference entries removed by truncation. -/
theorem cg_robust_good_mismatch_count {N n d : ℕ}
    (z x : Fin N → Fin n → Vec d) (B H : Finset (Fin N))
    (I : Finset (Fin N × Fin n)) (μ : Vec d) (α a : ℝ)
    (clean : ∀ i ∈ H, i ∉ B)
    (orig : ((Finset.univ.filter fun k : Fin N × Fin n => k.1 ∉ B ∧ x k.1 k.2 ≠ z k.1 k.2).card : ℝ) ≤
      α * N * n)
    (large : (1-a)*((N:ℝ)*n) ≤ I.card) :
    (∑ i ∈ H, ((Dset z x I μ i).card : ℝ)) ≤ (α+a)*N*n := by
  classical
  let S := (H ×ˢ (Finset.univ : Finset (Fin n))).filter
    (fun k => x k.1 k.2 ≠ ztr z I μ k.1 k.2)
  let A := Finset.univ.filter (fun k : Fin N × Fin n => k.1 ∉ B ∧ x k.1 k.2 ≠ z k.1 k.2)
  let J := (Finset.univ : Finset (Fin N × Fin n)) \ I
  have E : (∑ i ∈ H, ((Dset z x I μ i).card : ℝ)) = (S.card : ℝ) := by
    simp only [Dset,S,Finset.card_filter, Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      Finset.sum_product]
  have sub : S ⊆ A ∪ J := by
    intro k hk
    have Hk := (Finset.mem_product.mp (Finset.mem_filter.mp hk).1).1
    have diff := (Finset.mem_filter.mp hk).2
    by_cases h : k ∈ I
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, clean _ Hk,?_⟩
      rcases k with ⟨i,j⟩
      simpa only [ztr,if_pos h] using diff
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩))
  have JU : (J.card : ℝ)+(I.card : ℝ) = (N:ℝ)*n := by
    have JI := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    simpa only [J,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using
      (show (J.card : ℝ)+(I.card : ℝ) = ((Finset.univ : Finset (Fin N × Fin n)).card : ℝ) by exact_mod_cast JI)
  have f : (J.card : ℝ) ≤ a*N*n := by linarith [large,JU]
  have c : (S.card : ℝ) ≤ (A.card : ℝ)+(J.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card sub |>.trans (Finset.card_union_le A J))
  rw [E]
  linarith only [c,orig,f]

end CondGeoVerif.Supplement
end ReplayedModule2

-- CGFollowupRobustPerturbCaps
section ReplayedModule3
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_tau_max_nonneg {N n : ℕ} (u : Fin N → ℝ) (τ : Fin N → Fin n → ℝ) :
    0 ≤ tauMax u τ := by
  unfold tauMax
  exact (Finset.le_fold_max _).mpr (Or.inl le_rfl)

theorem cg_robust_tau_le_max {N n : ℕ} (u : Fin N → ℝ) (τ : Fin N → Fin n → ℝ)
    (i : Fin N) (j : Fin n) (up : 0 < u i) :
    τ i j ≤ tauMax u τ := by
  classical
  unfold tauMax
  exact (Finset.le_fold_max _).mpr (Or.inr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,up⟩,le_rfl⟩)

theorem cg_robust_capW_shrinks {N n : ℕ}
    (θ : ℝ) (θ0 : 0 ≤ θ) (θ2 : θ ≤ 2)
    (u : Fin N → ℝ) (u0 : ∀ i, 0 ≤ u i)
    (w τ : Fin N → Fin n → ℝ) (w0 : ∀ i j, 0 ≤ w i j)
    (τ0 : ∀ i j, 0 ≤ τ i j) (τz : ∀ i j, u i = 0 → τ i j = 0)
    (r : ℕ) (i : Fin N) (j : Fin n) :
    0 ≤ capW θ u w τ r i j ∧ capW θ u w τ r i j ≤ w i j := by
  unfold capW
  have B : 0 ≤ capGamma θ u τ*τ i j ∧ capGamma θ u τ*τ i j ≤ 1 := by
    constructor
    · exact mul_nonneg (div_nonneg θ0 (by linarith [cg_robust_tau_max_nonneg u τ])) (τ0 i j)
    · by_cases T : tauMax u τ = 0
      · simp [capGamma,T]
      by_cases Z : u i = 0
      · simp [τz i j Z]
      have Tp : 0 < tauMax u τ := lt_of_le_of_ne (cg_robust_tau_max_nonneg u τ) (Ne.symm T)
      have U : 0 < u i := lt_of_le_of_ne (u0 i) (Ne.symm Z)
      have M := cg_robust_tau_le_max u τ i j U
      have P := mul_le_mul_of_nonneg_left M θ0
      have Q := mul_le_mul_of_nonneg_right θ2 Tp.le
      unfold capGamma
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*tauMax u τ),one_mul]
      exact P.trans Q
  have p0 : 0 ≤ 1-capGamma θ u τ*τ i j := sub_nonneg.mpr B.2
  have p1 : 1-capGamma θ u τ*τ i j ≤ 1 := sub_le_self _ B.1
  exact ⟨mul_nonneg (w0 i j) (pow_nonneg p0 _),
    (mul_le_mul_of_nonneg_left (pow_le_one₀ p0 p1) (w0 i j)).trans_eq (mul_one _)⟩

theorem cg_robust_capU_value {N n : ℕ}
    (θ : ℝ) (u : Fin N → ℝ) (w τ : Fin N → Fin n → ℝ)
    (r : ℕ) (i : Fin N) :
    capU θ u w τ r i = 0 ∨ capU θ u w τ r i = u i := by
  induction r with
  | zero => exact Or.inr rfl
  | succ r hr =>
    by_cases H : loss (capW θ u w τ (r+1)) i < θ
    · simpa only [capU,if_pos H] using hr
    · exact Or.inl (by simp only [capU,if_neg H])

theorem cg_robust_capU_preserves_loss {N n : ℕ}
    (θ : ℝ) (u : Fin N → ℝ) (w τ : Fin N → Fin n → ℝ)
    (r : ℕ) (i : Fin N) (init : 0 < u i → loss w i < θ)
    (hp : 0 < capU θ u w τ r i) : loss (capW θ u w τ r) i < θ := by
  cases r with
  | zero =>
    have H : capW θ u w τ 0 = w := by ext a b; simp [capW]
    rw [H]
    exact init hp
  | succ r =>
    by_contra! h
    have H : capU θ u w τ (r+1) i = 0 := by simp only [capU,if_neg (not_lt.mpr h)]
    linarith

end CondGeoVerif.Supplement
end ReplayedModule3

-- CGFollowupRobustStageWeight
section ReplayedModule4
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_epoch_len_pos (d : ℕ) (dp : 0 < d) : 0 < epochLen d := by
  apply Nat.ceil_pos.mpr
  have E : (1:ℝ) ≤ d := by exact_mod_cast dp
  exact mul_pos (by norm_num) (Real.log_pos (by linarith))

set_option maxHeartbeats 1500000 in
/-- Active users keep their original outer weight and retain almost all
their inner sample mass throughout a legal Stage 1 trajectory. -/
theorem cg_robust_stage_weight_invariants {N n d : ℕ}
    (np : 0 < n) (dp : 0 < d) (x : Fin N → Fin n → Vec d)
    (ε a κ CQ K1 : ℝ) (tr : Stage1Traj N n) (K : ℕ)
    (P : IsStage1Prefix x ε a κ CQ K1 tr K)
    (θp : 0 < K1*a/ε) (θ2 : K1*a/ε ≤ 2) :
    ∀ t ≤ K*epochLen d,
      (∀ i, tr.u t i = 0 ∨ tr.u t i = 1/(N:ℝ)) ∧
      (∀ i j, 0 ≤ tr.w t i j ∧ tr.w t i j ≤ 1/(n:ℝ)) ∧
      (∀ i, 0 < tr.u t i → loss (tr.w t) i < K1*a/ε) := by
  let L := epochLen d
  let θ := K1*a/ε
  have Lp : 0 < L := cg_robust_epoch_len_pos d dp
  intro t
  induction t with
  | zero =>
    intro _
    rw [P.1,P.2.1]
    refine ⟨fun _ => Or.inr rfl,fun _ _ => ⟨by positivity,le_rfl⟩,?_⟩
    intro i _
    have nr : (n:ℝ) ≠ 0 := by exact_mod_cast np.ne'
    unfold loss userSum
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,one_div,mul_inv_cancel₀ nr,sub_self]
    exact θp
  | succ t ih =>
    intro ht
    have th : t < K*L := Nat.lt_of_succ_le ht
    obtain ⟨Uh,Wh,Hh⟩ := ih th.le
    let k := t/L
    have kK : k < K := (Nat.div_lt_iff_lt_mul Lp).mpr th
    have lo : k*L ≤ t := Nat.div_mul_le_self t L
    have hi : t < (k+1)*L := (Nat.div_lt_iff_lt_mul Lp).mp (Nat.lt_succ_self k)
    obtain ⟨score,zeros,yes,no⟩ := (P.2.2 k kK).2.2 t lo hi
    by_cases U : tr.Updated d t
    · obtain ⟨_,uEq,wEq⟩ := yes U
      rw [uEq,wEq]
      have U0 i : 0 ≤ tr.u t i := by
        rcases Uh i with h|h <;> rw [h] <;> positivity
      have W0 i j : 0 ≤ tr.w t i j := (Wh i j).1
      refine ⟨?_,?_,?_⟩
      · intro i
        rcases cg_robust_capU_value θ (tr.u t) (tr.w t) (tr.τ t) (tr.rstop t) i with h|h
        · exact Or.inl h
        · rw [h]
          exact Uh i
      · intro i j
        have A := cg_robust_capW_shrinks θ θp.le θ2 (tr.u t) U0 (tr.w t) (tr.τ t)
          W0 score.1 zeros (tr.rstop t) i j
        exact ⟨A.1,A.2.trans (Wh i j).2⟩
      · intro i h
        exact cg_robust_capU_preserves_loss θ (tr.u t) (tr.w t) (tr.τ t) (tr.rstop t) i (Hh i) h
    · obtain ⟨uEq,wEq⟩ := no U
      rw [uEq,wEq]
      exact ⟨Uh,Wh,Hh⟩

end CondGeoVerif.Supplement
end ReplayedModule4

-- CGFollowupRobustFinalCov
section ReplayedModule5
open DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_covS_direction {N n d : ℕ} (x : Fin N → Fin n → Vec d)
    (u : Fin N → ℝ) (w : Fin N → Fin n → ℝ) (v : Vec d) (vn : ‖v‖ = 1) :
    (∑ i,∑ j, u i * w i j * (inner ℝ v (x i j - wMean x u w))^2) ≤
      HighDimProb.QuadraticForms.opNorm (covS x u w) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (covS x u w)
  have I : inner ℝ v (L v) =
      ∑ i,∑ j, u i*w i j*(inner ℝ v (x i j-wMean x u w))^2 := by
    unfold L covS
    simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      inner_sum,real_inner_smul_right,cg_robust_outer_inner,prodW,pow_two]
  rw [← I]
  calc
    _ ≤ ‖v‖*‖L v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖*(‖L‖*‖v‖) := mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg _)
    _ = _ := by rw [vn,one_mul,mul_one]; rfl

theorem cg_robust_final_active_direction {N n d : ℕ} (Np : 0 < N) (np : 0 < n) (dp : 0 < d)
    (x : Fin N → Fin n → Vec d) (ε a κ CQ K1 : ℝ) (tr : Stage1Traj N n) (K : ℕ)
    (run : IsStage1Run x ε a κ CQ K1 tr K) (θp : 0 < K1*a/ε) (θ2 : K1*a/ε ≤ 2)
    (H : Finset (Fin N)) (hH : H ⊆ active (tr.u (K*epochLen d)))
    (v : Vec d) (vn : ‖v‖=1) :
    let u := tr.u (K*epochLen d)
    let w := tr.w (K*epochLen d)
    (∑ i ∈ H,∑ j, w i j*(inner ℝ v (x i j-wMean x u w))^2) ≤
      (N:ℝ)*(16*CQ*κ/(1-nu)) := by
  intro u w
  have nr : 0 < (N:ℝ) := by exact_mod_cast Np
  obtain ⟨U, W, L⟩ := cg_robust_stage_weight_invariants np dp x ε a κ CQ K1 tr K run.1 θp θ2 _ le_rfl
  have u0 i : 0 ≤ u i := by
    rcases U i with h|h
    · change u i=0 at h; simp [h]
    · change u i=1/(N:ℝ) at h; rw [h]; positivity
  have hU (i : Fin N) (hi : i ∈ H) : u i = 1/(N:ℝ) := by
    have hu : 0 < u i := (Finset.mem_filter.mp (hH hi)).2
    exact (U i).resolve_left hu.ne'
  have O := cg_robust_covS_direction x u w v vn
  have νp : 0 < 1-nu := by norm_num [nu]
  have F : HighDimProb.QuadraticForms.opNorm (covS x u w) ≤ 16*CQ*κ/(1-nu) := by
    apply (le_div_iff₀ νp).mpr
    rw [mul_comm]
    exact run.2.1.1.trans run.2.2
  have J : (∑ i ∈ H,∑ j,u i*w i j*(inner ℝ v (x i j - wMean x u w))^2) ≤
      ∑ i,∑ j,u i*w i j*(inner ℝ v (x i j - wMean x u w))^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) (fun i _ _ =>
      Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (u0 i) (W i j).1) (sq_nonneg _)))
  have E : (∑ i ∈ H,∑ j,u i*w i j*(inner ℝ v (x i j-wMean x u w))^2) =
      (1/(N:ℝ))*(∑ i ∈ H,∑ j,w i j*(inner ℝ v (x i j-wMean x u w))^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum,hU i hi]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have A := (J.trans O).trans F
  rw [E,one_div,inv_mul_eq_div] at A
  exact ((div_le_iff₀ nr).mp A).trans_eq (mul_comm _ _)

end CondGeoVerif.Supplement
end ReplayedModule5

-- CGFollowupRobustRowVariance
section ReplayedModule6
open DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_row_center_projection {N n d : ℕ} (x : Fin N → Fin n → Vec d)
    (w : Fin N → Fin n → ℝ) (i : Fin N) (hp : 0 < userSum w i) (v : Vec d) :
    ∑ j,w i j * inner ℝ v (x i j - userMean x w i) = 0 := by
  let s := userSum w i
  let a := ∑ j,w i j*inner ℝ v (x i j)
  have E : inner ℝ v (userMean x w i) = s⁻¹*a := by
    unfold userMean
    simp only [real_inner_smul_right,inner_sum,s,a]
  simp only [inner_sub_right,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,E]
  change a-s*(s⁻¹*a)=0
  rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul,sub_self]

theorem cg_robust_row_dir_variance_le {N n d : ℕ} (x : Fin N → Fin n → Vec d)
    (w : Fin N → Fin n → ℝ) (i : Fin N) (sP : 0 < userSum w i) (a v : Vec d) :
    (∑ j,w i j*(inner ℝ v (x i j-userMean x w i))^2) ≤
      ∑ j,w i j*(inner ℝ v (x i j-a))^2 := by
  let m := userMean x w i
  let t := inner ℝ v (m-a)
  let f (j : Fin n) := inner ℝ v (x i j-m)
  have f0 : ∑ j,w i j*f j=0 := cg_robust_row_center_projection x w i sP v
  have E j : inner ℝ v (x i j-a) = f j+t := by
    unfold f t
    rw [← inner_add_right]
    congr 1
    abel
  have J : (∑ j,w i j*(inner ℝ v (x i j-a))^2) =
      (∑ j,w i j*(f j)^2)+userSum w i*t^2 := by
    simp_rw [E,show ∀ j : Fin n,w i j*(f j+t)^2 =
       w i j*(f j)^2+(w i j*f j)*(2*t)+w i j*t^2 by intro j; ring]
    simp only [Finset.sum_add_distrib,← Finset.sum_mul,f0,zero_mul,add_zero,userSum]
  rw [J]
  exact le_add_of_nonneg_right (by positivity)

theorem cg_robust_active_centered_variance {N n d : ℕ} (Np : 0 < N) (np : 0 < n) (dp : 0 < d)
    (x : Fin N → Fin n → Vec d) (ε a κ CQ K1 : ℝ) (tr : Stage1Traj N n) (K : ℕ)
    (run : IsStage1Run x ε a κ CQ K1 tr K) (θp : 0 < K1*a/ε) (θ1 : K1*a/ε < 1)
    (H : Finset (Fin N)) (hH : H ⊆ active (tr.u (K*epochLen d)))
    (v : Vec d) (vn : ‖v‖=1) :
    let w := tr.w (K*epochLen d)
    (∑ i ∈ H,∑ j, w i j*(inner ℝ v (x i j-userMean x w i))^2) ≤
      (N:ℝ)*(16*CQ*κ/(1-nu)) := by
  intro w
  have θ2 : K1*a/ε ≤ 2 := by linarith
  obtain ⟨_,_,L⟩ := cg_robust_stage_weight_invariants np dp x ε a κ CQ K1 tr K run.1 θp θ2 _ le_rfl
  have row i (hi : i ∈ H) : 0 < userSum w i := by
    have H := L i (Finset.mem_filter.mp (hH hi)).2
    change 1-userSum w i < K1*a/ε at H
    linarith
  exact (Finset.sum_le_sum (fun i hi => cg_robust_row_dir_variance_le x w i (row i hi)
    (wMean x (tr.u (K*epochLen d)) w) v)).trans
    (cg_robust_final_active_direction Np np dp x ε a κ CQ K1 tr K run θp θ2 H hH v vn)

end CondGeoVerif.Supplement
end ReplayedModule6

-- CGFollowupRobustCleanRows
section ReplayedModule7
open DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

noncomputable def cgRobustUniformRows (N n : ℕ) : Fin N → Fin n → ℝ :=
  fun _ _ => 1/(n:ℝ)

theorem cg_robust_uniform_rows_mass {N n : ℕ} (np : 0 < n) (i : Fin N) :
    userSum (cgRobustUniformRows N n) i = 1 := by
  have nr : (n:ℝ) ≠ 0 := by exact_mod_cast np.ne'
  simp [userSum,cgRobustUniformRows,nr]

theorem cg_robust_uniform_truncated_mean {N n d : ℕ} (np : 0 < n)
    (z : Fin N → Fin n → Vec d) (I : Finset (Fin N × Fin n)) (μ : Vec d) (i : Fin N) :
    userMean (ztr z I μ) (cgRobustUniformRows N n) i = ztrBatch z I μ i := by
  rw [userMean,cg_robust_uniform_rows_mass np,inv_one,one_smul,ztrBatch]
  simp only [cgRobustUniformRows,one_div,Finset.smul_sum]

set_option maxHeartbeats 1500000 in
/-- Each clean row is centered at its own mean. The sum of its normalized
directional variances is controlled by one pooled stable reference. -/
theorem cg_robust_clean_within_rows {N n d : ℕ} (Np : 0 < N) (np : 0 < n)
    (z : Fin N → Fin n → Vec d) (I : Finset (Fin N × Fin n)) (μ u : Vec d)
    (e Δ : ℝ) (ep : 0 ≤ e) (Ipos : I.Nonempty)
    (S : IsStable (fun k : Fin N × Fin n => z k.1 k.2) I e Δ μ 1)
    (H : Finset (Fin N)) :
    (∑ i ∈ H,∑ j, (1/(n:ℝ))*(inner ℝ u (ztr z I μ i j-ztrBatch z I μ i))^2) ≤
      (N:ℝ)*(1+Δ^2/e)*‖u‖^2 := by
  classical
  let w := cgRobustUniformRows N n
  letI : DecidableEq (Fin N × Fin n) := Classical.decEq _
  let v (k : Fin N × Fin n) := if k ∈ I then z k.1 k.2 else μ
  let c := (Fintype.card (Fin N × Fin n) : ℝ)⁻¹ • ∑ k, v k
  letI : Nonempty (Fin N × Fin n) := ⟨⟨⟨0,Np⟩,⟨0,np⟩⟩⟩
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have Nr : 0 < (N:ℝ) := by exact_mod_cast Np
  have K : (Fintype.card (Fin N × Fin n) : ℝ)⁻¹ * (∑ k,(inner ℝ u (v k-c))^2) ≤
      (1+Δ^2/e)*‖u‖^2 := by
    have H := (cg_robust_pooled_centered_truncation (fun k : Fin N × Fin n => z k.1 k.2)
      I μ e Δ Ipos ep S).2 u
    simpa [v,c] using H
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul] at K
  rw [inv_mul_eq_div,div_le_iff₀ (mul_pos Nr nr)] at K
  have D (i : Fin N) :
      ∑ j,(1/(n:ℝ))*(inner ℝ u (ztr z I μ i j-ztrBatch z I μ i))^2 ≤
        ∑ j,(1/(n:ℝ))*(inner ℝ u (ztr z I μ i j-c))^2 := by
    have X := cg_robust_row_dir_variance_le (ztr z I μ) w i
      (by dsimp [w]; rw [cg_robust_uniform_rows_mass np]; norm_num) c u
    dsimp [w] at X
    rw [cg_robust_uniform_truncated_mean np] at X
    exact X
  calc
    _ ≤ ∑ i ∈ H,∑ j,(1/(n:ℝ))*(inner ℝ u (ztr z I μ i j-c))^2 :=
      Finset.sum_le_sum (fun i _ => D i)
    _ ≤ ∑ i : Fin N,∑ j : Fin n,(1/(n:ℝ))*(inner ℝ u (ztr z I μ i j-c))^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H)
        (fun i _ _ => Finset.sum_nonneg (fun j _ => by positivity))
    _ = (1/(n:ℝ))*(∑ k : Fin N × Fin n,(inner ℝ u (v k-c))^2) := by
      have E (i : Fin N) (j : Fin n) : v (i,j) = ztr z I μ i j := by
        by_cases h : (i,j) ∈ I <;> simp [v,ztr,h]
      rw [Finset.mul_sum,← Finset.univ_product_univ,Finset.sum_product]
      simp_rw [← Finset.mul_sum,E]
    _ ≤ _ := by
      rw [one_div,inv_mul_eq_div,div_le_iff₀ nr]
      exact K.trans_eq (by ring)

end CondGeoVerif.Supplement
end ReplayedModule7

-- CGFollowupRobustFractionalCS
section ReplayedModule8
open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

/-- Weighted finite Cauchy-Schwarz, with genuine zero weights allowed. -/
theorem cg_robust_fractional_cs {ι : Type*} (I : Finset ι)
    (w a x : ι → ℝ) (w0 : ∀ i ∈ I, 0 ≤ w i)
    (az : ∀ i ∈ I, w i = 0 → a i = 0) :
    ∑ i ∈ I, a i*x i ≤
      Real.sqrt (∑ i ∈ I, (a i)^2/(w i)) * Real.sqrt (∑ i ∈ I, w i*(x i)^2) := by
  let f := fun i => a i/Real.sqrt (w i)
  let g := fun i => Real.sqrt (w i)*x i
  have P (i) (hi : i ∈ I) : f i*g i = a i*x i := by
    by_cases h : w i = 0
    · simp [f,g,h,az i hi h]
    · have hp : 0 < w i := lt_of_le_of_ne (w0 i hi) (Ne.symm h)
      dsimp [f,g]
      field_simp [Real.sqrt_ne_zero'.mpr hp]
  have F (i) (hi : i ∈ I) : (f i)^2 = (a i)^2 / w i := by
    dsimp [f]; rw [div_pow,Real.sq_sqrt (w0 i hi)]
  have G (i) (hi : i ∈ I) : (g i)^2 = w i*(x i)^2 := by
    dsimp [g]; rw [mul_pow,Real.sq_sqrt (w0 i hi)]
  rw [← sum_congr rfl P,← sum_congr rfl F,← sum_congr rfl G]
  exact Real.sum_mul_le_sqrt_mul_sqrt I f g

open Classical in
/-- Per-entry quadratic weight change in rounding to a 0/1 subset. The one
additional unit is only charged when a heavy index is excluded. -/
theorem cg_robust_round_charge (w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1) (chosen : Prop)
    (H : chosen → (1/2:ℝ) ≤ w) :
    ((if chosen then 1 else 0) - w)^2 / w ≤
      (1-w) + if ¬chosen ∧ (1/2:ℝ) ≤ w then 1 else 0 := by
  classical
  by_cases h : chosen
  · have D := H h
    have wp : 0 < w := by linarith
    rw [if_pos h, if_neg (fun H => H.1 h), add_zero, div_le_iff₀ wp]
    nlinarith [mul_nonneg (show 0≤2*w-1 by linarith) (sub_nonneg.mpr w1)]
  · rw [if_neg h,zero_sub,neg_sq]
    by_cases z : w = 0
    · norm_num [z]
    · rw [pow_two,mul_div_cancel_right₀ _ z]
      by_cases W : (1/2:ℝ) ≤ w
      · rw [if_pos ⟨h,W⟩]; linarith
      · rw [if_neg (fun H => W H.2)]; linarith [lt_of_not_ge W]

end CondGeoVerif.Supplement
end ReplayedModule8

-- CGFollowupRobustWeightedOverlap
section ReplayedModule9
open Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_weight_residual_cs {I : Type*} [Fintype I] (p r x : I → ℝ)
    (r0 : ∀ i, 0 ≤ r i) (rp : ∀ i, r i ≤ p i) :
    ∑ i,(p i-r i)*x i ≤ Real.sqrt (∑ i,(p i-r i))*Real.sqrt (∑ i,p i*(x i)^2) := by
  have P0 i : 0 ≤ p i := (r0 i).trans (rp i)
  have D0 i : 0 ≤ p i-r i := sub_nonneg.mpr (rp i)
  have Dp i : p i-r i ≤ p i := sub_le_self _ (r0 i)
  have D i : (p i-r i)^2/p i ≤ p i-r i := by
    by_cases h : p i = 0
    · simpa only [h,div_zero] using D0 i
    · rw [div_le_iff₀ (lt_of_le_of_ne (P0 i) (Ne.symm h)),pow_two]
      exact mul_le_mul_of_nonneg_left (Dp i) (D0 i)
  have A := cg_robust_fractional_cs (Finset.univ : Finset I) p (fun i => p i-r i) x
    (fun i _ => P0 i) (fun i _ h => le_antisymm (by simpa only [h] using Dp i) (D0 i))
  exact A.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (Finset.sum_le_sum (fun i _ => D i))) (Real.sqrt_nonneg _))

/-- The same weighted overlap can compare any two centered distributions on
paired samples, without a lower bound on each individual observation weight. -/
theorem cg_robust_weighted_overlap_direction {I : Type*} [Fintype I]
    (p q r x y : I → ℝ) (u v X Y : ℝ)
    (r0 : ∀ i, 0 ≤ r i) (rp : ∀ i, r i ≤ p i) (rq : ∀ i, r i ≤ q i)
    (p1 : ∑ i,p i = 1) (q1 : ∑ i,q i = 1)
    (pMean : ∑ i,p i*(x i-u) = 0) (qMean : ∑ i,q i*(y i-v) = 0)
    (same : ∀ i, 0 < r i → x i = y i)
    (pVar : ∑ i,p i*(x i-u)^2 ≤ X) (qVar : ∑ i,q i*(y i-v)^2 ≤ Y) :
    let m := ∑ i,r i
    m*(u-v) ≤ Real.sqrt (1-m)*(Real.sqrt X+Real.sqrt Y) := by
  intro m
  have pr : ∑ i,(p i-r i) = 1-m := by rw [Finset.sum_sub_distrib,p1]
  have qr : ∑ i,(q i-r i) = 1-m := by rw [Finset.sum_sub_distrib,q1]
  have A := cg_robust_weight_residual_cs p r (fun i => x i-u) r0 rp
  have C := cg_robust_weight_residual_cs q r (fun i => -(y i-v)) r0 rq
  simp only [pr,qr,neg_sq] at A C
  have Aw := A.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt pVar) (Real.sqrt_nonneg _))
  have Cw := C.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt qVar) (Real.sqrt_nonneg _))
  have AA : (∑ i,(p i-r i)*(x i-u)) = -(∑ i,r i*(x i-u)) := by
    simp only [sub_mul,Finset.sum_sub_distrib,pMean,zero_sub]
  have CC : (∑ i,(q i-r i)*(-(y i-v))) = ∑ i,r i*(y i-v) := by
    simp only [mul_neg,Finset.sum_neg_distrib,sub_mul,Finset.sum_sub_distrib,qMean,zero_sub,neg_neg]
  have EE : (∑ i,r i*(y i-v))-(∑ i,r i*(x i-u)) = m*(u-v) := by
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 < r i
    · rw [same i h]
      ring
    · have R : r i=0 := le_antisymm (le_of_not_gt h) (r0 i)
      simp [R]
  rw [AA] at Aw
  rw [CC] at Cw
  rw [← EE]
  linarith only [Aw,Cw,mul_add (Real.sqrt (1-m)) (Real.sqrt X) (Real.sqrt Y)]

end CondGeoVerif.Supplement
end ReplayedModule9

-- CGFollowupRobustRowOverlap
section ReplayedModule10
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

/-- On each clean comparison row the matching observations have a common
subprobability weight, which is dominated by both normalized row laws. -/
theorem cg_robust_row_overlap_mass {N n d : ℕ} (np : 0 < n)
    (x z : Fin N → Fin n → Vec d) (w : Fin N → Fin n → ℝ)
    (i : Fin N) (I : Finset (Fin N × Fin n)) (μ : Vec d) (θ δ : ℝ)
    (weights : ∀ j, 0 ≤ w i j ∧ w i j ≤ 1/(n:ℝ))
    (lossb : loss w i ≤ θ) (db : ((Dset z x I μ i).card : ℝ) ≤ δ*n)
    (θ1 : θ < 1) :
    ∃ r : Fin n → ℝ,
      (∀ j, 0 ≤ r j ∧ r j ≤ w i j/userSum w i ∧ r j ≤ 1/(n:ℝ)) ∧
      (∀ j, 0 < r j → x i j=ztr z I μ i j) ∧
      (1-θ-δ ≤ ∑ j,r j) := by
  classical
  let s := userSum w i
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have sp : 0 < s := by unfold loss at lossb; dsimp [s]; linarith
  have s1 : s ≤ 1 := by
    unfold s userSum
    apply (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (weights j).2)).trans_eq
    simp [nr.ne']
  let r (j : Fin n) : ℝ := if x i j=ztr z I μ i j then w i j else 0
  have U j : w i j ≤ w i j/s := (le_div_iff₀ sp).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left s1 (weights j).1)
  refine ⟨r,?_,?_,?_⟩
  · intro j
    by_cases h : x i j=ztr z I μ i j
    · simp only [r,if_pos h]
      exact ⟨(weights j).1,U j,(weights j).2⟩
    · simp only [r,if_neg h]
      exact ⟨le_rfl,div_nonneg (weights j).1 sp.le,by positivity⟩
  · intro j h
    by_contra! h'
    simp [r,h'] at h
  · let D := Dset z x I μ i
    have H j : r j + (if j ∈ D then w i j else 0) = w i j := by
      by_cases h : x i j=ztr z I μ i j <;> simp [r,D,Dset,h]
    have E : (∑ j,r j)+(∑ j ∈ D,w i j)=s := by
      rw [show (∑ j ∈ D,w i j) = ∑ j, if j ∈ D then w i j else 0 by simp]
      rw [← Finset.sum_add_distrib]
      simp only [H,s,userSum]
    have B : (∑ j ∈ D,w i j) ≤ δ := by
      apply (Finset.sum_le_sum (fun j _ => (weights j).2)).trans
      rw [Finset.sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ nr]
      exact db
    change 1-s ≤ θ at lossb
    linarith

end CondGeoVerif.Supplement
end ReplayedModule10

-- CGFollowupRobustOverlapSquare
section ReplayedModule11
open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_weighted_overlap_dir_square {I : Type*} [Fintype I]
    (p q r x y : I → ℝ) (u v X Y c e : ℝ)
    (r0 : ∀ i, 0 ≤ r i) (rp : ∀ i, r i ≤ p i) (rq : ∀ i, r i ≤ q i)
    (p1 : ∑ i,p i = 1) (q1 : ∑ i,q i = 1)
    (pMean : ∑ i,p i*(x i-u) = 0) (qMean : ∑ i,q i*(y i-v) = 0)
    (same : ∀ i, 0 < r i → x i = y i)
    (pVar : ∑ i,p i*(x i-u)^2 ≤ X) (qVar : ∑ i,q i*(y i-v)^2 ≤ Y)
    (cp : 0 < c) (cm : c ≤ ∑ i,r i)
    (loss : 1-∑ i,r i ≤ e) :
    (u-v)^2 ≤ (2*e/c^2)*(X+Y) := by
  let m := ∑ i,r i
  have mp : 0 < m := cp.trans_le cm
  have m1 : m ≤ 1 := (sum_le_sum (fun i _ => rp i)).trans_eq p1
  have e0 : 0 ≤ e := (sub_nonneg.mpr m1).trans loss
  have X0 : 0 ≤ X := (sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
    mul_nonneg ((r0 i).trans (rp i)) (sq_nonneg _))).trans pVar
  have Y0 : 0 ≤ Y := (sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
    mul_nonneg ((r0 i).trans (rq i)) (sq_nonneg _))).trans qVar
  have A := cg_robust_weighted_overlap_direction p q r x y u v X Y r0 rp rq p1 q1 pMean qMean same pVar qVar
  have B := cg_robust_weighted_overlap_direction q p r y x v u Y X r0 rq rp q1 p1 qMean pMean
    (fun i h => (same i h).symm) qVar pVar
  change m*(u-v) ≤ Real.sqrt (1-m)*(Real.sqrt X+Real.sqrt Y) at A
  change m*(v-u) ≤ Real.sqrt (1-m)*(Real.sqrt Y+Real.sqrt X) at B
  rw [add_comm (Real.sqrt Y)] at B
  have Q : m*|u-v| ≤ Real.sqrt (1-m)*(Real.sqrt X+Real.sqrt Y) := by
    rw [show m*|u-v| = |m*(u-v)| by rw [abs_mul,abs_of_nonneg mp.le],abs_le]
    constructor
    · nlinarith only [B]
    · exact A
  have R : c*|u-v| ≤ Real.sqrt e*(Real.sqrt X+Real.sqrt Y) :=
    ((mul_le_mul_of_nonneg_right cm (abs_nonneg _)).trans Q).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt loss) (by positivity))
  have J := pow_le_pow_left₀ (by positivity : 0 ≤ c*|u-v|) R 2
  rw [mul_pow,mul_pow,Real.sq_sqrt e0,sq_abs] at J
  have K : (Real.sqrt X+Real.sqrt Y)^2 ≤ 2*(X+Y) := by
    nlinarith [Real.sq_sqrt X0,Real.sq_sqrt Y0,sq_nonneg (Real.sqrt X-Real.sqrt Y)]
  have L := J.trans (mul_le_mul_of_nonneg_left K e0)
  rw [show (2*e/c^2)*(X+Y) = (e*(2*(X+Y)))/c^2 by ring,le_div_iff₀ (sq_pos_of_pos cp)]
  simpa only [mul_comm] using L

end CondGeoVerif.Supplement
end ReplayedModule11

-- CGFollowupRobustRowPerturb
section ReplayedModule12
open DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
theorem cg_robust_row_perturb_sq {N n d : ℕ} (np : 0 < n)
    (x z : Fin N → Fin n → Vec d) (w : Fin N → Fin n → ℝ)
    (i : Fin N) (I : Finset (Fin N × Fin n)) (μ u : Vec d) (θ δ : ℝ)
    (weights : ∀ j, 0 ≤ w i j ∧ w i j ≤ 1/(n:ℝ))
    (lossb : loss w i ≤ θ) (db : ((Dset z x I μ i).card : ℝ) ≤ δ*n)
    (θh : θ ≤ 1/2) (θδ : θ+δ ≤ 1/2) (e0 : 0 ≤ θ+δ) :
    (inner ℝ u (userMean x w i-ztrBatch z I μ i))^2 ≤
      8*(θ+δ) * ((∑ j, 2*w i j*(inner ℝ u (x i j-userMean x w i))^2) +
        ∑ j,(1/(n:ℝ))*(inner ℝ u (ztr z I μ i j-ztrBatch z I μ i))^2) := by
  let s := userSum w i
  have sp : 0 < s := by unfold loss at lossb; dsimp [s]; linarith
  have sH : (1:ℝ)/2 ≤ s := by unfold loss at lossb; dsimp [s]; linarith
  obtain ⟨r,R,same,M⟩ := cg_robust_row_overlap_mass np x z w i I μ θ δ weights lossb db (by linarith)
  let a := inner ℝ u (userMean x w i)
  let b := inner ℝ u (ztrBatch z I μ i)
  let P (j : Fin n) := w i j/s
  let Q (j : Fin n) := 1/(n:ℝ)
  let X (j : Fin n) := inner ℝ u (x i j)
  let Y (j : Fin n) := inner ℝ u (ztr z I μ i j)
  let VX := ∑ j,2*w i j*(X j-a)^2
  let VY := ∑ j,Q j*(Y j-b)^2
  have p1 : ∑ j,P j = 1 := by unfold P; rw [← Finset.sum_div]; exact div_self sp.ne'
  have q1 : ∑ j,Q j = 1 := cg_robust_uniform_rows_mass (N:=N) np i
  have pn : ∑ j,P j*(X j-a) = 0 := by
    have H := cg_robust_row_center_projection x w i sp u
    simp only [inner_sub_right] at H
    unfold P X a
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div,H,zero_div]
  have qn : ∑ j,Q j*(Y j-b) = 0 := by
    have H := cg_robust_row_center_projection (ztr z I μ) (cgRobustUniformRows N n) i
      (by rw [cg_robust_uniform_rows_mass np]; norm_num) u
    rw [cg_robust_uniform_truncated_mean np] at H
    simpa only [inner_sub_right,cgRobustUniformRows,Q,Y,b] using H
  have ms j (h : 0 < r j) : X j = Y j := congrArg (inner ℝ u) (same j h)
  have PV : ∑ j,P j*(X j-a)^2 ≤ VX := by
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change w i j/s ≤ 2*w i j
    rw [div_le_iff₀ sp]
    nlinarith only [mul_nonneg (weights j).1 (show 0 ≤ 2*s-1 by linarith)]
  have B := cg_robust_weighted_overlap_dir_square P Q r X Y a b VX VY (1/2) (θ+δ)
    (fun j => (R j).1) (fun j => (R j).2.1) (fun j => (R j).2.2)
    p1 q1 pn qn ms PV (le_refl _) (by norm_num) (by linarith) (by linarith)
  simp only [X,Y,a,b,← inner_sub_right,VX,VY,Q] at B
  convert B using 1 <;> ring

end CondGeoVerif.Supplement
end ReplayedModule12

-- CGFollowupRobustPsdAverage
section ReplayedModule13
open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_psd_average_le {ι : Type*} {d : ℕ} (H : Finset ι) (v : ι → Vec d) (B : ℝ)
    (bound : ∀ u : Vec d, ‖u‖=1 →
      (H.card : ℝ)⁻¹ * ∑ i ∈ H,(inner ℝ u (v i))^2 ≤ B) :
    (B • (1 : Matrix (Fin d) (Fin d) ℝ) -
      (H.card : ℝ)⁻¹ • ∑ i ∈ H,outer (v i)).PosSemidef := by
  classical
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · have O (i : ι) : (outer (v i)).IsHermitian := by
      have A : (outer (v i)).PosSemidef := by
        simpa only [outer,star_trivial] using Matrix.posSemidef_vecMulVec_self_star ((v i) : Fin d → ℝ)
      exact A.isHermitian
    have Sum (S : Finset ι) : (∑ i ∈ S,outer (v i)).IsHermitian := by
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using Matrix.isHermitian_zero
      | insert i s hi ih => rw [Finset.sum_insert hi]; exact (O i).add ih
    exact (Matrix.isHermitian_one.smul (by exact star_trivial B : IsSelfAdjoint B)).sub
      ((Sum H).smul (by exact star_trivial _ : IsSelfAdjoint ((H.card:ℝ)⁻¹)))
  · intro x
    let u : Vec d := WithLp.toLp 2 x
    have X : ∀ u : Vec d, (H.card : ℝ)⁻¹ * ∑ i ∈ H,(inner ℝ u (v i))^2 ≤ B*‖u‖^2 := by
      intro u
      by_cases Z : u = 0
      · simp [Z]
      have up : 0 < ‖u‖ := norm_pos_iff.mpr Z
      let g := ‖u‖⁻¹ • u
      have g1 : ‖g‖=1 := by simp [g,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr up),inv_mul_cancel₀ up.ne']
      have E : u = ‖u‖ • g := by rw [show g=‖u‖⁻¹ • u by rfl,smul_smul,mul_inv_cancel₀ up.ne',one_smul]
      have J := mul_le_mul_of_nonneg_right (bound g g1) (sq_nonneg ‖u‖)
      conv_lhs => rw [E]
      simp only [real_inner_smul_left,mul_pow,← Finset.mul_sum] 
      exact (le_of_eq (by ring)).trans J
    let A : Matrix (Fin d) (Fin d) ℝ := B • (1 : Matrix (Fin d) (Fin d) ℝ) -
      (H.card : ℝ)⁻¹ • ∑ i ∈ H,outer (v i)
    change 0 ≤ dotProduct (star x) (A.mulVec x)
    have E : dotProduct (star x) (A.mulVec x) = inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) A u) := by
      rw [Matrix.inner_toEuclideanCLM]
      simp [u]
    rw [E]
    simp only [A,map_sub,map_smul,map_one,map_sum,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.sum_apply,
      inner_sub_right,inner_sum,real_inner_smul_right,real_inner_self_eq_norm_sq,cg_robust_outer_inner,← pow_two]
    exact sub_nonneg.mpr (X u)

end CondGeoVerif.Supplement
end ReplayedModule13

-- CGFollowupRobustPerturbSecond
section ReplayedModule14
open DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

noncomputable def cgPerturbScale (κ CQ : ℝ) : ℝ :=
  32*CQ*κ/(1-nu) + κ

set_option maxHeartbeats 1500000 in
theorem cg_robust_perturb_sq_stage {N n d : ℕ} (Np : 0 < N) (np : 0 < n) (dp : 0 < d)
    (x z : Fin N → Fin n → Vec d) (ε a CQ K0 K1 Δ : ℝ)
    (I : Finset (Fin N × Fin n)) (μ : Vec d) (B H : Finset (Fin N))
    (Ipos : I.Nonempty) (ap : 0 < a) (εp : 0 < ε) (K00 : 0 ≤ K0)
    (κC : 0 ≤ CQ) (S : IsStable (fun k : Fin N × Fin n => z k.1 k.2) I a Δ μ 1)
    (θp : 0 < K1*a/ε) (θδ : (K1+K0)*a/ε ≤ 1/2)
    (tr : Stage1Traj N n) (K : ℕ) (run : IsStage1Run x ε a (kappaP a Δ) CQ K1 tr K)
    (hH : H ⊆ regular K0 a ε z x B I μ ∩ active (tr.u (K*epochLen d)))
    (u : Vec d) (un : ‖u‖=1) :
    let w := tr.w (K*epochLen d)
    (∑ i ∈ H,(inner ℝ u (userMean x w i-ztrBatch z I μ i))^2) ≤
      (N:ℝ)*(8*((K1+K0)*a/ε))*cgPerturbScale (kappaP a Δ) CQ := by
  intro w
  let θ := K1*a/ε
  let δ := K0*a/ε
  let e := (K1+K0)*a/ε
  have E : θ+δ=e := by dsimp [θ,δ,e]; ring
  have δ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have θh : θ ≤ 1/2 := by linarith
  have θ₂ : θ ≤ 2 := by linarith
  have θ₁ : θ < 1 := by linarith
  have e0 : 0 ≤ e := by rw [← E]; positivity
  have A : H ⊆ active (tr.u (K*epochLen d)) := fun i hi => (Finset.mem_inter.mp (hH hi)).2
  obtain ⟨_,W,L⟩ := cg_robust_stage_weight_invariants np dp x ε a (kappaP a Δ) CQ K1 tr K
    run.1 θp θ₂ _ le_rfl
  have R (i : Fin N) (hi : i ∈ H) : ((Dset z x I μ i).card : ℝ) ≤ δ*n :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp (hH hi)).1).2
  have P (i : Fin N) (hi : i ∈ H) := cg_robust_row_perturb_sq np x z w i I μ u θ δ
    (W i) (L i (Finset.mem_filter.mp (A hi)).2).le (R i hi) θh (E.trans_le θδ) (E.trans_ge e0)
  have P' (i : Fin N) (hi : i ∈ H) : (inner ℝ u (userMean x w i-ztrBatch z I μ i))^2 ≤
      (8*e)*((∑ j, 2*w i j*(inner ℝ u (x i j-userMean x w i))^2) +
              ∑ j,(1/(n:ℝ))*(inner ℝ u (ztr z I μ i j-ztrBatch z I μ i))^2) := by
    simpa only [E] using P i hi
  have X := cg_robust_active_centered_variance Np np dp x ε a (kappaP a Δ) CQ K1 tr K run θp θ₁ H A u un
  have Y := cg_robust_clean_within_rows Np np z I μ u a Δ ap.le Ipos S H
  rw [un,one_pow,mul_one] at Y
  have J := Finset.sum_le_sum (fun i hi => P' i hi)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at J
  apply J.trans
  have X' : (∑ i ∈ H,∑ j,2*w i j*(inner ℝ u (x i j-userMean x w i))^2) ≤
      2*((N:ℝ)*(16*CQ*kappaP a Δ/(1-nu))) := by
    have Q := mul_le_mul_of_nonneg_left X (by norm_num : (0:ℝ)≤2)
    simp_rw [Finset.mul_sum] at Q
    simpa only [mul_assoc] using Q
  apply (mul_le_mul_of_nonneg_left (add_le_add X' Y) (by positivity : 0 ≤ 8*e)).trans_eq
  unfold cgPerturbScale kappaP
  ring

set_option maxHeartbeats 1500000 in
theorem cg_robust_perturb_psd_stage {N n d : ℕ} (Np : 0 < N) (np : 0 < n) (dp : 0 < d)
    (x z : Fin N → Fin n → Vec d) (ε a CQ K0 K1 Δ cH : ℝ)
    (I : Finset (Fin N × Fin n)) (μ : Vec d) (B H : Finset (Fin N))
    (Ipos : I.Nonempty) (ap : 0 < a) (εp : 0 < ε) (K00 : 0 ≤ K0)
    (CQ0 : 0 ≤ CQ) (cHp : 0 < cH) (Hbig : cH*(N:ℝ) ≤ H.card)
    (S : IsStable (fun k : Fin N × Fin n => z k.1 k.2) I a Δ μ 1)
    (θp : 0 < K1*a/ε) (θδ : (K1+K0)*a/ε ≤ 1/2)
    (tr : Stage1Traj N n) (K : ℕ) (run : IsStage1Run x ε a (kappaP a Δ) CQ K1 tr K)
    (hH : H ⊆ regular K0 a ε z x B I μ ∩ active (tr.u (K*epochLen d))) :
    let w := tr.w (K*epochLen d)
    let C := (8*(K1+K0))*cgPerturbScale (kappaP a Δ) CQ / cH
    ((C*a/ε) • (1 : Matrix (Fin d) (Fin d) ℝ) - (H.card : ℝ)⁻¹ •
      ∑ i ∈ H,outer (userMean x w i-ztrBatch z I μ i)).PosSemidef := by
  intro w C
  have Nr : 0 < (N:ℝ) := by exact_mod_cast Np
  have Hp : 0 < (H.card:ℝ) := (mul_pos cHp Nr).trans_le Hbig
  apply cg_robust_psd_average_le
  intro u un
  have J := cg_robust_perturb_sq_stage Np np dp x z ε a CQ K0 K1 Δ I μ B H Ipos ap εp K00 CQ0 S θp θδ tr K run hH u un
  rw [inv_mul_eq_div,div_le_iff₀ Hp]
  have νp : 0 < 1-nu := by norm_num [nu]
  have Kp : 0 < K1 := by
    have H := (lt_div_iff₀ εp).mp θp
    exact pos_of_mul_pos_left (by simpa only [zero_mul] using H) ap.le
  have scale : 0 ≤ C*a/ε := by
    dsimp [C,cgPerturbScale,kappaP]
    positivity
  apply J.trans
  have E : (N:ℝ)*(8*((K1+K0)*a/ε))*cgPerturbScale (kappaP a Δ) CQ =
      C*a/ε*(cH*(N:ℝ)) := by
    dsimp [C]
    field_simp [cHp.ne',εp.ne']
    <;> ring
  rw [E]
  exact mul_le_mul_of_nonneg_left Hbig scale

end CondGeoVerif.Supplement
end ReplayedModule14

-- CGFollowupRobustPerturbParameters
section ReplayedModule15
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_alphaP_bounds (Cref α δ : ℝ) (N n d : ℕ) (Cr : 0 < Cref)
    (Np : 0 < N) (np : 0 < n) (dp : 0 < d) (α0 : 0 ≤ α) (δp : 0 < δ) (δu : δ < 1/10) :
    0 < alphaP Cref N n d α δ ∧ Cref*α ≤ alphaP Cref N n d α δ := by
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have Nr : 0 < (N:ℝ) := by exact_mod_cast Np
  have dr : 0 < (d:ℝ) := by exact_mod_cast dp
  have D : 0 < Lδ δ := by
    unfold Lδ
    apply Real.log_pos
    exact (lt_div_iff₀ δp).mpr (by linarith)
  unfold alphaP
  constructor
  · positivity
  · gcongr
    exact le_add_of_nonneg_right (by positivity)

theorem cg_robust_kappa_fixed (CΔ a : ℝ) (ap : 0 < a) :
    kappaP a (deltaP CΔ a) = 1+CΔ^2 := by
  rw [kappaP,deltaP,mul_pow,Real.sq_sqrt ap.le,mul_div_cancel_right₀ _ ap.ne']

theorem cg_robust_perturb_small_parameters (K0 K1 a ε : ℝ)
    (aP : 0 < a) (εp : 0 < ε) (εu : ε < 1) (K01 : 1 ≤ K0)
    (KK : 2*K0 ≤ K1) (h : 10*K1*a < ε) :
    a < 1/2 ∧ 0 < K1*a/ε ∧ (K1+K0)*a/ε ≤ 1/2 := by
  have K1p : 0 < K1 := by linarith
  have K1a : 2*a ≤ K1*a := mul_le_mul_of_nonneg_right (by linarith) aP.le
  refine ⟨by linarith, by positivity, ?_⟩
  apply (div_le_iff₀ εp).mpr
  have K0a : (2*K0)*a ≤ K1*a := mul_le_mul_of_nonneg_right KK aP.le
  nlinarith only [K0a,h,εp]

theorem cg_robust_reference_large_nonempty {N n : ℕ} (I : Finset (Fin N × Fin n))
    (Np : 0 < N) (np : 0 < n) (a : ℝ) (au : a < 1)
    (Hl : (1-a)*((N:ℝ)*n) ≤ I.card) : I.Nonempty := by
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have Nr : 0 < (N:ℝ) := by exact_mod_cast Np
  have r : 0 < (I.card:ℝ) := (mul_pos (by linarith : 0 < 1-a) (mul_pos Nr nr)).trans_le Hl
  exact Finset.card_pos.mp (by exact_mod_cast r)

end CondGeoVerif.Supplement
end ReplayedModule15

-- CGFollowupRobustDensity
section ReplayedModule16
open Finset DoubleCorrRME Matrix
open scoped BigOperators Matrix RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_hermitian_sum {ι : Type*} {d : ℕ} (T : Finset ι)
    (F : ι → Matrix (Fin d) (Fin d) ℝ) (H : ∀ i ∈ T, (F i).IsHermitian) :
    (∑ i ∈ T,F i).IsHermitian := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Matrix.isHermitian_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (H i (Finset.mem_insert_self _ _)).add (ih (fun j hj => H j (Finset.mem_insert_of_mem hj)))

theorem cg_robust_outer_hermitian {d : ℕ} (v : Vec d) : (outer v).IsHermitian := by
  have P : (outer v).PosSemidef := by
    simpa only [outer,star_trivial] using Matrix.posSemidef_vecMulVec_self_star (v : Fin d → ℝ)
  exact P.isHermitian

theorem cg_robust_covS_hermitian {N n d : ℕ} (x : Fin N → Fin n → Vec d)
    (u : Fin N → ℝ) (w : Fin N → Fin n → ℝ) : (covS x u w).IsHermitian := by
  unfold covS
  apply cg_robust_hermitian_sum
  intro i _
  apply cg_robust_hermitian_sum
  intro j _
  exact (cg_robust_outer_hermitian _).smul (star_trivial _)

set_option maxHeartbeats 1500000 in
theorem cg_robust_mmw_factor {d : ℕ} (dp : 0 < d)
    (η : ℝ) (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (l t : ℕ)
    (FH : ∀ s ∈ Finset.Ico l t, (F s).IsHermitian) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ,
      mmwDensity η F l t = Bᴴ*B ∧ (Bᴴ*B).trace = 1 := by
  let A := η • ∑ s ∈ Finset.Ico l t,F s
  let A₂ : Matrix (Fin d) (Fin d) ℝ := (1/2:ℝ) • A
  let R := NormedSpace.exp A₂
  let M := NormedSpace.exp A
  let s := M.trace
  letI : Nonempty (Fin d) := ⟨⟨0,dp⟩⟩
  have H : A.IsHermitian := (cg_robust_hermitian_sum _ F FH).smul (star_trivial _)
  have H₂ : A₂.IsHermitian := H.smul (star_trivial _)
  have RH : R.IsHermitian := H₂.exp
  have Rs : A₂+A₂=A := by
    unfold A₂
    rw [← add_smul]
    norm_num
  have E : M = Rᴴ*R := by
    rw [RH.eq]
    have C := Matrix.exp_add_of_commute A₂ A₂ (Commute.refl _)
    rw [Rs] at C
    exact C
  have Rnz : R ≠ 0 := (Matrix.isUnit_exp A₂).ne_zero
  have sp : 0 < s := by
    unfold s
    rw [E]
    exact lt_of_le_of_ne (Matrix.posSemidef_conjTranspose_mul_self R).trace_nonneg
      (Ne.symm (fun h => Rnz (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h)))
  let B := (Real.sqrt s)⁻¹ • R
  have BP : Bᴴ*B = s⁻¹ • M := by
    unfold B
    rw [Matrix.conjTranspose_smul,star_trivial,smul_mul_smul,← E,← pow_two,inv_pow,Real.sq_sqrt sp.le]
  refine ⟨B, BP.symm,?_⟩
  rw [BP,Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ sp.ne']

theorem cg_robust_psi_factor {N n d : ℕ} (dp : 0 < d) (x : Fin N → Fin n → Vec d)
    (tr : Stage1Traj N n) (k t : ℕ) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ,
      tr.psi x k t = Bᴴ*B ∧ (Bᴴ*B).trace = 1 := by
  unfold Stage1Traj.psi
  exact cg_robust_mmw_factor dp _ _ _ _ (fun s _ => cg_robust_covS_hermitian x _ _)

end CondGeoVerif.Supplement
end ReplayedModule16

-- CGFollowupRobustScoreScalar
section ReplayedModule17
open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_weight_real_cs {I : Type*} (H : Finset I) (p x : I → ℝ)
    (p0 : ∀ i ∈ H, 0 ≤ p i) :
    (∑ i ∈ H,p i*x i)^2 ≤ (∑ i ∈ H,p i)*(∑ i ∈ H,p i*(x i)^2) := by
  let f i := Real.sqrt (p i)
  let g i := Real.sqrt (p i)*x i
  have E₁ : (∑ i ∈ H,f i*g i) = ∑ i ∈ H,p i*x i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp [f,g]
    rw [← mul_assoc,← pow_two,Real.sq_sqrt (p0 i hi)]
  have E₂ : (∑ i ∈ H,(f i)^2) = ∑ i ∈ H,p i :=
    Finset.sum_congr rfl (fun i hi => by exact Real.sq_sqrt (p0 i hi))
  have E₃ : (∑ i ∈ H,(g i)^2) = ∑ i ∈ H,p i*(x i)^2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp [g]
    rw [mul_pow,Real.sq_sqrt (p0 i hi)]
  have C := Finset.sum_mul_sq_le_sq_mul_sq H f g
  simpa only [E₁,E₂,E₃] using C

set_option maxHeartbeats 1300000 in
/-- Centering the entire weighted sample can increase the good part's
second moment by at most the bad fraction times the total second moment. -/
theorem cg_robust_good_score_real {I : Type*} [Fintype I] [DecidableEq I]
    (G : Finset I) (p x : I → ℝ) (a c : ℝ)
    (p0 : ∀ i, 0 ≤ p i) (center : ∑ i,p i*(x i-a) = 0)
    (gp : 0 < ∑ i ∈ G,p i) :
    let T := Finset.univ \ G
    let P := ∑ i,p i
    (∑ i ∈ G,p i*(x i-a)^2) ≤ (∑ i ∈ G,p i*(x i-c)^2) +
      ((∑ i ∈ T,p i)/P)*(∑ i,p i*(x i-a)^2) := by
  intro T P
  let W := ∑ i ∈ G,p i
  let Z := ∑ i ∈ T,p i
  let A := ∑ i ∈ G,p i*(x i-a)^2
  let B := ∑ i ∈ T,p i*(x i-a)^2
  let S := ∑ i ∈ G,p i*(x i-a)
  let Q := ∑ i ∈ G,p i*(x i-c)^2
  have split (f : I → ℝ) : ∑ i ∈ G,f i + ∑ i ∈ T,f i = ∑ i,f i := by
    dsimp [T]
    rw [add_comm,Finset.sum_sdiff (Finset.subset_univ G)]
  have Pw : P=W+Z := (split p).symm
  have Z0 : 0 ≤ Z := Finset.sum_nonneg (fun i _ => p0 i)
  have Pp : 0 < P := Pw ▸ add_pos_of_pos_of_nonneg gp Z0
  have F : S+(∑ i ∈ T,p i*(x i-a))=0 := (split _).trans center
  have EG : S^2 ≤ W*A := cg_robust_weight_real_cs G p (fun i => x i-a) (fun i _ => p0 i)
  have EB : S^2 ≤ Z*B := by
    have H := cg_robust_weight_real_cs T p (fun i => x i-a) (fun i _ => p0 i)
    rwa [show (∑ i ∈ T,p i*(x i-a)) = -S by linarith only [F],neg_sq] at H
  have qAB : (∑ i,p i*(x i-a)^2) = A+B := (split _).symm
  have HS : P*S^2 ≤ W*Z*(A+B) := by
    have h₁ := mul_le_mul_of_nonneg_left EG Z0
    have h₂ := mul_le_mul_of_nonneg_left EB gp.le
    rw [Pw]
    nlinarith only [h₁,h₂]
  let d := a-c
  have ex : Q=A+(2*d)*S+W*d^2 := by
    unfold Q A S W
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold d
    ring
  have L : W*A ≤ W*Q+S^2 := by
    rw [ex]
    nlinarith only [sq_nonneg (S+W*d)]
  change A ≤ Q + Z/P*(∑ i,p i*(x i-a)^2)
  rw [qAB]
  apply le_of_mul_le_mul_left _ (mul_pos Pp gp)
  calc
    _ = P*(W*A) := by ring
    _ ≤ P*(W*Q+S^2) := mul_le_mul_of_nonneg_left L Pp.le
    _ ≤ P*(W*Q)+W*Z*(A+B) := by nlinarith only [HS]
    _ = _ := by field_simp [Pp.ne'] <;> ring

end CondGeoVerif.Supplement
end ReplayedModule17

-- CGFollowupRobustDensityRows
section ReplayedModule18
open Finset DoubleCorrRME Matrix
open scoped BigOperators Matrix RealInnerProductSpace
namespace CondGeoVerif.Supplement

noncomputable def cgRobustMatrixRow {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : Vec d :=
  WithLp.toLp 2 (fun j => B i j)

theorem cg_robust_factor_trace {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    (Bᴴ * B).trace = ∑ i, ‖cgRobustMatrixRow B i‖^2 := by
  simp only [Matrix.trace,Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_trivial, ← pow_two]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
  simp [cgRobustMatrixRow,dotProduct,pow_two]

theorem cg_robust_factor_quad {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (v : Vec d) :
    quad (Bᴴ*B) v = ∑ i,(inner ℝ (cgRobustMatrixRow B i) v)^2 := by
  have E : quad (Bᴴ*B) v = (v : Fin d → ℝ) ⬝ᵥ ((Bᴴ*B) *ᵥ (v : Fin d → ℝ)) := by
    rw [Matrix.dot_mulVec_eq_sum_sum]
    exact Finset.sum_comm
  rw [E,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]
  have F : (v : Fin d → ℝ) ᵥ* Bᴴ = B *ᵥ (v : Fin d → ℝ) := by
    ext i
    simp only [Matrix.vecMul,Matrix.mulVec,Matrix.conjTranspose_apply,star_trivial,dotProduct,
      mul_comm]
  rw [F]
  simp only [dotProduct,pow_two]
  exact Finset.sum_congr rfl fun i _ => by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
    rfl

theorem cg_robust_factor_quad_nonneg {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (v : Vec d) :
    0 ≤ quad (Bᴴ*B) v := by
  rw [cg_robust_factor_quad]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

set_option maxHeartbeats 1500000 in
theorem cg_robust_good_score_factor {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (G : Finset ι) (p : ι → ℝ) (x : ι → Vec d) (a c : Vec d)
    (Q : Matrix (Fin d) (Fin d) ℝ) (p0 : ∀ i, 0 ≤ p i)
    (center : ∑ i,p i • (x i-a) = 0)
    (gp : 0 < ∑ i ∈ G,p i) :
    let T := Finset.univ \ G
    let P := ∑ i,p i
    (∑ i ∈ G,p i * quad (Qᴴ*Q) (x i-a)) ≤
      (∑ i ∈ G,p i * quad (Qᴴ*Q) (x i-c)) +
      ((∑ i ∈ T,p i)/P)*(∑ i,p i * quad (Qᴴ*Q) (x i-a)) := by
  intro T P
  let L j := cgRobustMatrixRow Q j
  have rowCenter j : ∑ i,p i*inner ℝ (L j) (x i-a) = 0 := by
    have H := congrArg (inner ℝ (L j)) center
    simpa only [inner_sum,real_inner_smul_right,inner_zero_right] using H
  have row (j : Fin d) : (∑ i ∈ G,p i*(inner ℝ (L j) (x i-a))^2) ≤
      (∑ i ∈ G,p i*(inner ℝ (L j) (x i-c))^2) +
      ((∑ i ∈ T,p i)/P)*(∑ i,p i*(inner ℝ (L j) (x i-a))^2) := by
    have H := cg_robust_good_score_real G p (fun i => inner ℝ (L j) (x i))
      (inner ℝ (L j) a) (inner ℝ (L j) c) p0
      (by simpa only [inner_sub_right] using rowCenter j) gp
    simpa only [inner_sub_right] using H
  have E (A : Finset ι) (m : Vec d) :
      (∑ i ∈ A,p i*quad (Qᴴ*Q) (x i-m)) =
        ∑ j : Fin d,∑ i ∈ A,p i*(inner ℝ (L j) (x i-m))^2 := by
    simp only [cg_robust_factor_quad,Finset.mul_sum,L]
    exact Finset.sum_comm
  rw [E G a,E G c,E Finset.univ a]
  have R := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => row j)
  rwa [Finset.sum_add_distrib,← Finset.mul_sum] at R

end CondGeoVerif.Supplement
end ReplayedModule18

-- CGFollowupRobustGoodQuad
section ReplayedModule19
open Finset DoubleCorrRME Matrix
open scoped BigOperators Matrix RealInnerProductSpace
namespace CondGeoVerif.Supplement

open Classical in
set_option maxHeartbeats 1500000 in
theorem cg_robust_clean_quad_factor {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (z : ι → Vec d) (I G : Finset ι) (μ : Vec d) (a Δ : ℝ)
    (a0 : 0 ≤ a) (Ipos : I.Nonempty) (S : IsStable z I a Δ μ 1)
    (B : Matrix (Fin d) (Fin d) ℝ) (tr : (Bᴴ*B).trace = 1)
    (p : ι → ℝ) (p0 : ∀ i, 0 ≤ p i)
    (pmax : ∀ i, p i ≤ (Fintype.card ι : ℝ)⁻¹) :
    (∑ i ∈ G,p i*quad (Bᴴ*B) ((if i ∈ I then z i else μ)-μ)) ≤ 1+Δ^2/a := by
  classical
  let V (i : ι) := (if i ∈ I then z i else μ)-μ
  let L (j : Fin d) := cgRobustMatrixRow B j
  let m := (Fintype.card ι : ℝ)
  let κ := 1+Δ^2/a
  have mp : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  have κ0 : 0 ≤ κ := by dsimp [κ]; positivity
  have q0 i : 0 ≤ quad (Bᴴ*B) (V i) := cg_robust_factor_quad_nonneg B (V i)
  have D (u : Vec d) : m⁻¹*(∑ i,(inner ℝ u (V i))^2) ≤ κ*‖u‖^2 := by
    have H := cg_robust_stable_full_second z I μ a Δ Ipos a0 S u
    have C : 0 < (I.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr Ipos
    have le : (I.card:ℝ) ≤ m := by dsimp [m]; exact_mod_cast Finset.card_le_univ I
    rw [inv_mul_eq_div,div_le_iff₀ C] at H
    rw [inv_mul_eq_div,div_le_iff₀ mp]
    have E : (∑ i,(inner ℝ u (V i))^2) = ∑ i ∈ I,(inner ℝ u (z i-μ))^2 := by
      simp only [V,ite_sub,sub_self]
      simp_rw [apply_ite (inner ℝ u),inner_zero_right,ite_pow,zero_pow (by decide : (2:ℕ)≠0)]
      rw [← Finset.sum_filter]
      congr 1; ext i; simp
    rw [E]
    exact H.trans (mul_le_mul_of_nonneg_left le (by positivity))
  change (∑ i ∈ G,p i*quad (Bᴴ*B) (V i)) ≤ κ
  calc
    _ ≤ ∑ i ∈ G,m⁻¹*quad (Bᴴ*B) (V i) := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (pmax i) (q0 i))
    _ ≤ ∑ i,m⁻¹*quad (Bᴴ*B) (V i) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ G) (fun i _ _ => mul_nonneg (inv_nonneg.mpr mp.le) (q0 i))
    _ = ∑ j : Fin d,m⁻¹*∑ i,(inner ℝ (L j) (V i))^2 := by
      simp only [cg_robust_factor_quad,Finset.mul_sum,L]
      exact Finset.sum_comm
    _ ≤ ∑ j : Fin d,κ*‖L j‖^2 := Finset.sum_le_sum (fun j _ => D (L j))
    _ = κ := by rw [← Finset.mul_sum,show (∑ j,‖L j‖^2) = 1 from (cg_robust_factor_trace B).symm.trans tr,mul_one]

end CondGeoVerif.Supplement
end ReplayedModule19

-- CGFollowupRobustRegularCount
section ReplayedModule20
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- Irregular rows are bounded by the user corruptions plus Markov's
inequality for the total count of truncated disagreements. -/
theorem cg_robust_irregular_card {N n d : ℕ} (np : 0 < n)
    (z x : Fin N → Fin n → Vec d) (B : Finset (Fin N))
    (I : Finset (Fin N × Fin n)) (μ : Vec d) (α a ε K0 : ℝ)
    (θp : 0 < K0*a/ε)
    (Bbig : (B.card:ℝ) ≤ ε*N)
    (orig : ((Finset.univ.filter fun k : Fin N × Fin n => k.1 ∉ B ∧ x k.1 k.2 ≠ z k.1 k.2).card : ℝ) ≤
      α * N * n)
    (large : (1-a)*((N:ℝ)*n) ≤ I.card) :
    (((Finset.univ : Finset (Fin N)) \ regular K0 a ε z x B I μ).card : ℝ) ≤
      ε*N + (α+a)*N/(K0*a/ε) := by
  classical
  let G := (Finset.univ : Finset (Fin N)) \ B
  let R := regular K0 a ε z x B I μ
  let J := G \ R
  let θ := K0*a/ε
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have Jbad (i : Fin N) (hi : i ∈ J) : θ*(n:ℝ) ≤ (Dset z x I μ i).card := by
    have H := Finset.mem_sdiff.mp hi
    have L : ¬ ((Dset z x I μ i).card:ℝ) ≤ θ*n := fun h =>
      H.2 (Finset.mem_filter.mpr ⟨H.1,h⟩)
    exact (lt_of_not_ge L).le
  have E := cg_robust_good_mismatch_count z x B J I μ α a
    (fun i hi => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2) orig large
  have Jb : (J.card:ℝ) ≤ (α+a)*N/θ := by
    have M := (Finset.sum_le_sum Jbad).trans E
    rw [Finset.sum_const,nsmul_eq_mul] at M
    apply (le_div_iff₀ θp).mpr
    apply le_of_mul_le_mul_right _ nr
    simpa only [mul_assoc] using M
  have sub : (Finset.univ \ R) ⊆ B ∪ J := by
    intro i hi
    by_cases h : i ∈ B
    · exact Finset.mem_union.mpr (Or.inl h)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩,(Finset.mem_sdiff.mp hi).2⟩))
  have C : ((Finset.univ \ R).card:ℝ) ≤ (B.card:ℝ)+(J.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card sub |>.trans (Finset.card_union_le B J))
  exact C.trans (add_le_add Bbig Jb)

end CondGeoVerif.Supplement
end ReplayedModule20

-- CGFollowupRobustScoreDominance
section ReplayedModule21
open DoubleCorrRME Finset Matrix
open scoped BigOperators Matrix RealInnerProductSpace
namespace CondGeoVerif.Supplement

open Classical in
noncomputable def cgRobustMatched {N n : ℕ} (R : Finset (Fin N)) (D : Fin N → Finset (Fin n)) :
    Finset (Fin N × Fin n) :=
  Finset.univ.filter fun k => k.1 ∈ R ∧ k.2 ∉ D k.1

theorem cg_robust_product_cap {N n : ℕ} (Np : 0 < N) (np : 0 < n)
    (u : Fin N → ℝ) (w : Fin N → Fin n → ℝ)
    (U : ∀ i, u i=0 ∨ u i=1/(N:ℝ))
    (W : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1/(n:ℝ)) :
    ∀ k : Fin N × Fin n, 0 ≤ prodW u w k.1 k.2 ∧
      prodW u w k.1 k.2 ≤ ((N:ℝ)*n)⁻¹ := by
  intro k
  unfold prodW
  rcases U k.1 with h|h
  · rw [h,zero_mul]
    exact ⟨le_rfl,by positivity⟩
  · rw [h]
    exact ⟨mul_nonneg (by positivity) (W k.1 k.2).1, (mul_le_mul_of_nonneg_left (W k.1 k.2).2 (by positivity)).trans_eq (by
      simp only [one_div,mul_inv])⟩

set_option maxHeartbeats 1500000 in
theorem cg_robust_total_weight_center {N n d : ℕ}
    (x : Fin N → Fin n → Vec d) (u : Fin N → ℝ) (w : Fin N → Fin n → ℝ)
    (p0 : ∀ k : Fin N × Fin n, 0 ≤ prodW u w k.1 k.2)
    (Pp : 0 < ∑ k : Fin N × Fin n,prodW u w k.1 k.2) :
    ∑ k : Fin N × Fin n,prodW u w k.1 k.2 • (x k.1 k.2 - wMean x u w) = 0 := by
  let p (k : Fin N × Fin n) := prodW u w k.1 k.2
  let P := ∑ k,p k
  have E : l1P (prodW u w) = P := by
    unfold l1P P
    rw [← Finset.univ_product_univ,Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => abs_of_nonneg (p0 (i,j))
  have M : wMean x u w = P⁻¹ • ∑ k, p k • x k.1 k.2 := by
    unfold wMean
    rw [E,← Finset.univ_product_univ,Finset.sum_product]
  rw [M]
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
  rw [smul_smul,mul_inv_cancel₀ Pp.ne',one_smul,sub_self]

set_option maxHeartbeats 1500000 in
theorem cg_robust_good_que_bound {N n d : ℕ} (Np : 0 < N) (np : 0 < n)
    (x z : Fin N → Fin n → Vec d) (u : Fin N → ℝ) (w : Fin N → Fin n → ℝ)
    (I : Finset (Fin N × Fin n)) (μ : Vec d) (a Δ CQ : ℝ)
    (a0 : 0 ≤ a) (Ipos : I.Nonempty)
    (S : IsStable (fun k : Fin N × Fin n => z k.1 k.2) I a Δ μ 1)
    (U : ∀ i, u i=0 ∨ u i=1/(N:ℝ))
    (W : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1/(n:ℝ))
    (G : Finset (Fin N × Fin n)) (matchG : ∀ k ∈ G, x k.1 k.2 = ztr z I μ k.1 k.2)
    (Q : Matrix (Fin d) (Fin d) ℝ) (tr : (Qᴴ*Q).trace = 1) :
    let p : Fin N × Fin n → ℝ := fun k => prodW u w k.1 k.2
    let P := ∑ k,p k
    let pb := ∑ k ∈ Finset.univ \ G,p k
    let σ := ∑ k,p k * queScore x u w (Qᴴ*Q) k.1 k.2
    (1/2:ℝ) ≤ P → pb ≤ P/64 → (64:ℝ) ≤ CQ → CQ*kappaP a Δ ≤ σ →
      (∑ k ∈ G,p k * queScore x u w (Qᴴ*Q) k.1 k.2) ≤ σ/32 := by
  classical
  intro p P pb σ Plo pbHi CQ64 high
  have Pp : 0 < P := by linarith
  letI : Nonempty (Fin N × Fin n) := ⟨(⟨0,Np⟩,⟨0,np⟩)⟩
  have p0 k : 0 ≤ p k := (cg_robust_product_cap Np np u w U W k).1
  have pmax k : p k ≤ (Fintype.card (Fin N × Fin n):ℝ)⁻¹ := by
    simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using (cg_robust_product_cap Np np u w U W k).2
  have σ0 : 0 ≤ σ := Finset.sum_nonneg fun k _ =>
    mul_nonneg (p0 k) (cg_robust_factor_quad_nonneg Q _)
  have ps : (∑ k ∈ G,p k)+pb=P := by
    unfold pb P
    rw [add_comm,Finset.sum_sdiff (Finset.subset_univ G)]
  have gp : 0 < ∑ k ∈ G,p k := by linarith
  have M := cg_robust_good_score_factor G p (fun k => x k.1 k.2) (wMean x u w) μ Q p0
    (cg_robust_total_weight_center x u w p0 Pp) gp
  have D := cg_robust_clean_quad_factor (fun k : Fin N × Fin n => z k.1 k.2)
    I G μ a Δ a0 Ipos S Q tr p p0 pmax
  have D' : (∑ k ∈ G,p k*quad (Qᴴ*Q) (x k.1 k.2-μ)) ≤ kappaP a Δ := by
    refine le_trans (le_of_eq ?_) D
    apply Finset.sum_congr rfl
    intro k hk
    rcases k with ⟨i,j⟩
    rw [matchG (i,j) hk]
    by_cases V : (i,j) ∈ I <;> simp [ztr,V]
  have db : pb/P ≤ (1:ℝ)/64 := (div_le_iff₀ Pp).mpr (by linarith)
  have κ0 : 0 ≤ kappaP a Δ := by unfold kappaP; positivity
  have κ64 : kappaP a Δ ≤ σ/64 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 64)).mpr
    have H : kappaP a Δ * 64 ≤ CQ*kappaP a Δ := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right CQ64 κ0
    exact H.trans high
  change _ ≤ _ + (pb/P)*σ at M
  change (∑ k ∈ G,p k*queScore x u w (Qᴴ*Q) k.1 k.2) ≤ _ at M
  have J := M.trans (add_le_add (D'.trans κ64) (mul_le_mul_of_nonneg_right db σ0))
  linarith

end CondGeoVerif.Supplement
end ReplayedModule21

-- CGFollowupRobustApproxDominance
section ReplayedModule22
open DoubleCorrRME Finset Matrix
open scoped BigOperators Matrix RealInnerProductSpace
namespace CondGeoVerif.Supplement

noncomputable def cgRobustPairMass {N n : ℕ} (u : Fin N → ℝ) (w : Fin N → Fin n → ℝ)
    (G : Finset (Fin N × Fin n)) : ℝ :=
  ∑ k ∈ G, prodW u w k.1 k.2

noncomputable def cgRobustPairScore {N n : ℕ} (u : Fin N → ℝ) (w τ : Fin N → Fin n → ℝ)
    (G : Finset (Fin N × Fin n)) : ℝ :=
  ∑ k ∈ G, prodW u w k.1 k.2 * τ k.1 k.2

theorem cg_robust_pairing_score {N n : ℕ} (u : Fin N → ℝ) (w τ : Fin N → Fin n → ℝ) :
    pairing (prodW u w) τ = cgRobustPairScore u w τ Finset.univ := by
  unfold pairing cgRobustPairScore
  rw [← Finset.univ_product_univ,Finset.sum_product]

set_option maxHeartbeats 1500000 in
theorem cg_robust_updated_approx_dominance {N n d : ℕ} (Np : 0 < N) (np : 0 < n) (dp : 0 < d)
    (x z : Fin N → Fin n → Vec d) (I : Finset (Fin N × Fin n)) (μ : Vec d) (a Δ CQ : ℝ)
    (a0 : 0 ≤ a) (Ipos : I.Nonempty)
    (S : IsStable (fun k : Fin N × Fin n => z k.1 k.2) I a Δ μ 1)
    (tr : Stage1Traj N n) (k t : ℕ) (kt : t / epochLen d = k)
    (U : ∀ i, tr.u t i=0 ∨ tr.u t i=1/(N:ℝ))
    (W : ∀ i j, 0 ≤ tr.w t i j ∧ tr.w t i j ≤ 1/(n:ℝ))
    (A : IsApproxQUE nu x (tr.u t) (tr.w t) (tr.psi x k t) (tr.τ t))
    (Up : tr.Updated d t) (high : 16*CQ*kappaP a Δ < tr.Λhat k)
    (CQ64 : (64:ℝ) ≤ CQ)
    (G : Finset (Fin N × Fin n)) (matchG : ∀ k ∈ G, x k.1 k.2=ztr z I μ k.1 k.2)
    (Plo : (1/2:ℝ) ≤ cgRobustPairMass (tr.u t) (tr.w t) Finset.univ)
    (Pbad : cgRobustPairMass (tr.u t) (tr.w t) (Finset.univ \ G) ≤
      cgRobustPairMass (tr.u t) (tr.w t) Finset.univ/64) :
    cgRobustPairScore (tr.u t) (tr.w t) (tr.τ t) G ≤
      cgRobustPairScore (tr.u t) (tr.w t) (tr.τ t) Finset.univ/16 := by
  let u := tr.u t
  let w := tr.w t
  let τ := tr.τ t
  obtain ⟨B,hB,TB⟩ := cg_robust_psi_factor dp x tr k t
  let τ₀ := queScore x u w (Bᴴ*B)
  let σ := cgRobustPairScore u w τ₀ Finset.univ
  let s := cgRobustPairScore u w τ Finset.univ
  have p0 (j : Fin N × Fin n) : 0 ≤ prodW u w j.1 j.2 := (cg_robust_product_cap Np np u w U W j).1
  have Ap (G' : Finset (Fin N × Fin n)) : (1-nu)*cgRobustPairScore u w τ₀ G' ≤
      cgRobustPairScore u w τ G' ∧
      cgRobustPairScore u w τ G' ≤ (1+nu)*cgRobustPairScore u w τ₀ G' := by
    have H (j : Fin N × Fin n) :
        (1-nu)*(prodW u w j.1 j.2*τ₀ j.1 j.2) ≤ prodW u w j.1 j.2*τ j.1 j.2 ∧
        prodW u w j.1 j.2*τ j.1 j.2 ≤ (1+nu)*(prodW u w j.1 j.2*τ₀ j.1 j.2) := by
      rcases U j.1 with h|h
      · change u j.1=0 at h
        simp [prodW,h]
      · have P : 0 < u j.1 := by change u j.1=1/(N:ℝ) at h; rw [h]; positivity
        have J := A.2 j.1 P j.2
        rw [hB] at J
        change (1-nu)*τ₀ j.1 j.2 ≤ τ j.1 j.2 ∧ τ j.1 j.2 ≤ (1+nu)*τ₀ j.1 j.2 at J
        exact ⟨(by nlinarith only [mul_le_mul_of_nonneg_left J.1 (p0 j)]),
          (by nlinarith only [mul_le_mul_of_nonneg_left J.2 (p0 j)])⟩
    unfold cgRobustPairScore
    rw [Finset.mul_sum,Finset.mul_sum]
    exact ⟨Finset.sum_le_sum (fun j _ => (H j).1),Finset.sum_le_sum (fun j _ => (H j).2)⟩
  have sUp : tr.Λhat k/10 < s := by
    have H := Up
    unfold Stage1Traj.Updated at H
    rwa [kt,cg_robust_pairing_score] at H
  have κ0 : 0 ≤ kappaP a Δ := by unfold kappaP; positivity
  have CQ0 : 0 ≤ CQ := by linarith
  have K0 : 0 ≤ CQ*kappaP a Δ := mul_nonneg CQ0 κ0
  have sigUp := (Ap Finset.univ).2
  have sigLow := (Ap Finset.univ).1
  have κσ : CQ*kappaP a Δ ≤ σ := by
    change s ≤ (1+nu)*σ at sigUp
    simp only [nu] at sigUp
    nlinarith only [sUp,high,sigUp,K0]
  have Q1 := cg_robust_good_que_bound Np np x z u w I μ a Δ CQ a0 Ipos S U W G matchG B TB
    Plo Pbad CQ64 κσ
  have G₀ : cgRobustPairScore u w τ₀ G ≤ σ/32 := Q1
  have T := (Ap G).2.trans (mul_le_mul_of_nonneg_left G₀ (by norm_num [nu]))
  change (1-nu)*σ ≤ s at sigLow
  have s0 : 0 ≤ s := Finset.sum_nonneg fun j _ => mul_nonneg (p0 j) (A.1 j.1 j.2)
  simp only [nu] at T sigLow
  exact T.trans (by linarith)

end CondGeoVerif.Supplement
end ReplayedModule22

-- CGFollowupRobustBadMass
section ReplayedModule23
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_matched_agrees {N n d : ℕ}
    (z x : Fin N → Fin n → Vec d) (R : Finset (Fin N))
    (I : Finset (Fin N × Fin n)) (μ : Vec d) :
    ∀ k ∈ cgRobustMatched R (Dset z x I μ), x k.1 k.2 = ztr z I μ k.1 k.2 := by
  intro k hk
  by_contra! h
  exact (Finset.mem_filter.mp hk).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

set_option maxHeartbeats 1500000 in
theorem cg_robust_fixed_bad_mass {N n d : ℕ} (Np : 0 < N) (np : 0 < n)
    (z x : Fin N → Fin n → Vec d) (B : Finset (Fin N))
    (I : Finset (Fin N × Fin n)) (μ : Vec d) (α a ε K0 : ℝ)
    (Bbig : (B.card:ℝ) ≤ ε*N) (θp : 0 < K0*a/ε)
    (orig : ((Finset.univ.filter fun k : Fin N × Fin n => k.1 ∉ B ∧ x k.1 k.2 ≠ z k.1 k.2).card : ℝ) ≤
      α * N * n)
    (large : (1-a)*((N:ℝ)*n) ≤ I.card)
    (u : Fin N → ℝ) (w : Fin N → Fin n → ℝ)
    (U : ∀ i, u i=0 ∨ u i=1/(N:ℝ))
    (W : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1/(n:ℝ)) :
    let R := regular K0 a ε z x B I μ
    let G := cgRobustMatched R (Dset z x I μ)
    cgRobustPairMass u w (Finset.univ \ G) ≤ ε + (α+a)/(K0*a/ε) + (α+a) := by
  classical
  intro R G
  let J := (Finset.univ : Finset (Fin N)) \ R
  let D := Dset z x I μ
  let S := (R ×ˢ (Finset.univ : Finset (Fin n))).filter fun k => k.2 ∈ D k.1
  let T := J ×ˢ (Finset.univ : Finset (Fin n))
  let θ := K0*a/ε
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have Nr : 0 < (N:ℝ) := by exact_mod_cast Np
  have clean (i : Fin N) (hi : i ∈ R) : i ∉ B :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
  have Db := cg_robust_good_mismatch_count z x B R I μ α a clean orig large
  have Sc : (S.card:ℝ) = ∑ i ∈ R,((D i).card:ℝ) := by
    simp only [S,D,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_filter]
    simp
  have Tc : (T.card:ℝ) = (J.card:ℝ)*n := by
    simp only [T,Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.cast_mul]
  have sub : (Finset.univ \ G) ⊆ T ∪ S := by
    intro k hk
    have Dg := (Finset.mem_sdiff.mp hk).2
    by_cases h : k.1 ∈ R
    · have h' : k.2 ∈ D k.1 := by
        by_contra! hz
        exact Dg (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hz⟩)
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩,h'⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_product.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩,Finset.mem_univ _⟩))
  have C : ((Finset.univ \ G).card:ℝ) ≤ (T.card:ℝ)+(S.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card sub |>.trans (Finset.card_union_le T S))
  have Jb := cg_robust_irregular_card np z x B I μ α a ε K0 θp Bbig orig large
  have Wb := Finset.sum_le_sum (s:=Finset.univ \ G) (fun k _ =>
    (cg_robust_product_cap Np np u w U W k).2)
  unfold cgRobustPairMass
  apply Wb.trans
  rw [Finset.sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (mul_pos Nr nr)]
  rw [Tc,Sc] at C
  change (J.card:ℝ) ≤ ε*N+(α+a)*N/θ at Jb
  have H := mul_le_mul_of_nonneg_right Jb nr.le
  have E : (ε*N+(α+a)*N/θ)*n+(α+a)*N*n =
      (ε+(α+a)/θ+(α+a))*((N:ℝ)*n) := by ring
  change _ ≤ (ε+(α+a)/θ+(α+a))*_
  rw [← E]
  nlinarith only [C,H,Db]

end CondGeoVerif.Supplement
end ReplayedModule23

-- CGFollowupRobustBookConstants
section ReplayedModule24
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

noncomputable def cgLedgerBad (A K1 : ℝ) : ℝ := (A+2)*(3*K1/2)+A+1
noncomputable def cgLedgerScale (A K1 : ℝ) : ℝ := (A+2)+3*cgLedgerBad A K1+(2*A+3)

theorem cg_robust_ledger_small_coefficients (A K0 K1 α a ε : ℝ)
    (A0 : 0 ≤ A) (K01 : 1 ≤ K0) (KK : 2*K0 ≤ K1)
    (αA : α ≤ A*a) (ap : 0 < a) (εp : 0 < ε) (big : 10*K1*a < ε) :
    let θ := K1*a/ε
    let δ := K0*a/ε
    let L := cgLedgerBad A K1
    0 < δ ∧ 0 < θ ∧ θ ≤ 1/10 ∧ 0 < θ-δ ∧ a ≤ ε ∧
      (α+a)/δ ≤ (A+1)*ε ∧
      (α+a) ≤ (A+1)*a ∧
      L*a/(θ-δ) ≤ L*ε := by
  intro θ δ L
  have K0p : 0 < K0 := by linarith
  have K1p : 0 < K1 := by linarith
  have θp : 0 < θ := by dsimp [θ]; positivity
  have δp : 0 < δ := by dsimp [δ]; positivity
  have hθ : θ ≤ 1/10 := by
    change K1*a/ε ≤ _
    rw [div_le_iff₀ εp]
    linarith
  have aε : a ≤ ε := by
    have d := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 10*K1 by linarith) ap.le
    linarith
  have tot : α+a ≤ (A+1)*a := by nlinarith
  have dlt : 0 < K1-K0 := by linarith
  have E : θ-δ = (K1-K0)*a/ε := by dsimp [θ,δ]; ring
  have Ep : 0 < θ-δ := by rw [E]; positivity
  have L0 : 0 ≤ L := by dsimp [L,cgLedgerBad]; positivity
  have H : (α+a)/δ ≤ (A+1)*ε := by
    apply (div_le_iff₀ δp).mpr
    have J : ((A+1)*ε)*δ=(A+1)*a*K0 := by dsimp [δ]; field_simp [εp.ne'] <;> ring
    rw [J]
    exact tot.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left K01 (show 0 ≤ (A+1)*a by positivity))
  have T : L*a/(θ-δ) ≤ L*ε := by
    apply (div_le_iff₀ Ep).mpr
    have J : (L*ε)*(θ-δ)=L*a*(K1-K0) := by
      rw [E]
      field_simp [εp.ne']
      <;> ring
    rw [J]
    have K : 1 ≤ K1-K0 := by linarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left K (show 0 ≤ L*a by positivity)
  exact ⟨δp,θp,hθ,Ep,aε,H,tot,T⟩

end CondGeoVerif.Supplement
end ReplayedModule24

-- CGFollowupRobustFreeze
section ReplayedModule25
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_cap_step_fraction {N n : ℕ} (θ : ℝ) (θ0 : 0 ≤ θ)
    (u : Fin N → ℝ) (τ : Fin N → Fin n → ℝ)
    (u0 : ∀ i, 0 ≤ u i) (τ0 : ∀ i j, 0 ≤ τ i j)
    (τz : ∀ i j, u i=0 → τ i j=0) (i : Fin N) (j : Fin n) :
    0 ≤ capGamma θ u τ*τ i j ∧ capGamma θ u τ*τ i j ≤ θ/2 := by
  have Tmax := cg_robust_tau_max_nonneg u τ
  have γ0 : 0 ≤ capGamma θ u τ := div_nonneg θ0 (by linarith)
  refine ⟨mul_nonneg γ0 (τ0 i j),?_⟩
  by_cases Z : tauMax u τ=0
  · simp [capGamma,Z] <;> positivity
  by_cases U : u i=0
  · simp [τz i j U] <;> positivity
  have Tp : 0 < tauMax u τ := lt_of_le_of_ne Tmax (Ne.symm Z)
  have Up : 0 < u i := lt_of_le_of_ne (u0 i) (Ne.symm U)
  have le := cg_robust_tau_le_max u τ i j Up
  change θ/(2*tauMax u τ)*τ i j ≤ θ/2
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*tauMax u τ)]
  exact (mul_le_mul_of_nonneg_left le θ0).trans_eq (by ring)

theorem cg_robust_capW_succ {N n : ℕ} (θ : ℝ) (u : Fin N → ℝ)
    (w τ : Fin N → Fin n → ℝ) (r : ℕ) (i : Fin N) (j : Fin n) :
    capW θ u w τ (r+1) i j = capW θ u w τ r i j * (1-capGamma θ u τ*τ i j) := by
  simp [capW,pow_succ,mul_assoc]

theorem cg_robust_capU_nonneg {N n : ℕ} (θ : ℝ) (u : Fin N → ℝ)
    (w τ : Fin N → Fin n → ℝ) (r : ℕ) (i : Fin N) (u0 : 0 ≤ u i) :
    0 ≤ capU θ u w τ r i := by
  rcases cg_robust_capU_value θ u w τ r i with h|h <;> rw [h] <;> positivity

theorem cg_robust_capU_succ_zero {N n : ℕ} (θ : ℝ) (u : Fin N → ℝ)
    (w τ : Fin N → Fin n → ℝ) (r : ℕ) (i : Fin N)
    (h : capU θ u w τ r i=0) : capU θ u w τ (r+1) i=0 := by
  simp [capU,h]

noncomputable def cgRobustFrozen {N n : ℕ} (θ : ℝ) (u : Fin N → ℝ)
    (w τ f : Fin N → Fin n → ℝ) : ℕ → Fin N → Fin n → ℝ
  | 0 => f
  | r+1 => fun i j => if 0 < capU θ u w τ r i then capW θ u w τ (r+1) i j
      else cgRobustFrozen θ u w τ f r i j

theorem cg_robust_frozen_active {N n : ℕ} (θ : ℝ) (u : Fin N → ℝ)
    (w τ f : Fin N → Fin n → ℝ) (r : ℕ) (i : Fin N) (j : Fin n)
    (u0 : 0 ≤ u i) (F : 0 < u i → f i j = w i j)
    (h : 0 < capU θ u w τ r i) : cgRobustFrozen θ u w τ f r i j = capW θ u w τ r i j := by
  cases r with
  | zero => simpa [cgRobustFrozen,capW] using F h
  | succ r =>
    have prev : 0 < capU θ u w τ r i := by
      by_contra! h'
      have z := le_antisymm h' (cg_robust_capU_nonneg θ u w τ r i u0)
      rw [cg_robust_capU_succ_zero θ u w τ r i z] at h
      exact (lt_irrefl _ h)
    simp only [cgRobustFrozen,if_pos prev]

theorem cg_robust_freeze_decrement {N n : ℕ} (Np : 0 < N) (θ : ℝ) (u : Fin N → ℝ)
    (w τ f : Fin N → Fin n → ℝ) (r : ℕ) (i : Fin N) (j : Fin n)
    (U : u i = 0 ∨ u i = 1/(N:ℝ))
    (F : 0 < u i → f i j = w i j) :
    cgRobustFrozen θ u w τ f r i j - cgRobustFrozen θ u w τ f (r+1) i j =
      ((N:ℝ)*capGamma θ u τ)*(capP θ u w τ r i j*τ i j) := by
  have Nr : (N:ℝ) ≠ 0 := by exact_mod_cast Np.ne'
  have u0 : 0 ≤ u i := by rcases U with h|h <;> rw [h] <;> positivity
  by_cases h : 0 < capU θ u w τ r i
  · have E : capU θ u w τ r i = 1/(N:ℝ) := by
      have A := (cg_robust_capU_value θ u w τ r i).resolve_left h.ne'
      rw [A] at h ⊢
      exact U.resolve_left h.ne'
    simp only [cgRobustFrozen,if_pos h]
    rw [cg_robust_frozen_active θ u w τ f r i j u0 F h,cg_robust_capW_succ]
    unfold capP prodW
    rw [E]
    field_simp [Nr]
    <;> ring
  · have Z := le_antisymm (le_of_not_gt h) (cg_robust_capU_nonneg θ u w τ r i u0)
    simp [cgRobustFrozen,if_neg h,capP,prodW,Z]

end CondGeoVerif.Supplement
end ReplayedModule25

-- CGFollowupRobustFreezeLoss
section ReplayedModule26
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
theorem cg_robust_cap_loss_increment {N n : ℕ} (np : 0 < n) (θ : ℝ)
    (θ0 : 0 ≤ θ) (θ₂ : θ ≤ 2)
    (u : Fin N → ℝ) (u0 : ∀ i, 0 ≤ u i)
    (w τ : Fin N → Fin n → ℝ) (w0 : ∀ i j, 0 ≤ w i j)
    (w1 : ∀ i j, w i j ≤ 1/(n:ℝ))
    (τ0 : ∀ i j, 0 ≤ τ i j) (τz : ∀ i j, u i=0 → τ i j=0)
    (r : ℕ) (i : Fin N) :
    loss (capW θ u w τ (r+1)) i ≤ loss (capW θ u w τ r) i+θ/2 := by
  let v := capW θ u w τ r
  let q := capW θ u w τ (r+1)
  have nr : (n:ℝ) ≠ 0 := by exact_mod_cast np.ne'
  have V (j : Fin n) : 0 ≤ v i j ∧ v i j ≤ w i j :=
    cg_robust_capW_shrinks θ θ0 θ₂ u u0 w τ w0 τ0 τz r i j
  have P j : v i j-q i j ≤ (θ/2)*v i j := by
    change capW θ u w τ r i j - capW θ u w τ (r+1) i j ≤ _
    rw [cg_robust_capW_succ]
    have H := mul_le_mul_of_nonneg_right
      (cg_robust_cap_step_fraction θ θ0 u τ u0 τ0 τz i j).2 (V j).1
    change v i j-v i j*(1-capGamma θ u τ*τ i j) ≤ _
    nlinarith only [H]
  have C : (∑ j,v i j) ≤ 1 := by
    apply (Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => ((V j).2.trans (w1 i j)))).trans_eq
    simp [nr]
  have M := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => P j)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at M
  have J := M.trans (mul_le_mul_of_nonneg_left C (by positivity : 0 ≤ θ/2))
  change 1-(∑ j,q i j) ≤ 1-(∑ j,v i j)+θ/2
  linarith only [J]

set_option maxHeartbeats 1500000 in
theorem cg_robust_frozen_invariant {N n : ℕ} (np : 0 < n) (θ : ℝ)
    (θ0 : 0 ≤ θ) (θ₂ : θ ≤ 2)
    (u : Fin N → ℝ) (U0 : ∀ i, 0 ≤ u i)
    (w τ f : Fin N → Fin n → ℝ)
    (W0 : ∀ i j, 0 ≤ w i j) (W1 : ∀ i j, w i j ≤ 1/(n:ℝ))
    (τ0 : ∀ i j, 0 ≤ τ i j) (τz : ∀ i j, u i=0 → τ i j=0)
    (WL : ∀ i, 0 < u i → loss w i < θ)
    (F0 : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1/(n:ℝ))
    (Agree : ∀ i, 0 < u i → ∀ j, f i j=w i j)
    (FHi : ∀ i, loss f i ≤ 3*θ/2)
    (FLo : ∀ i, u i=0 → θ ≤ loss f i)
    (r : ℕ) :
    let fr := cgRobustFrozen θ u w τ f r
    (∀ i j, 0 ≤ fr i j ∧ fr i j ≤ 1/(n:ℝ)) ∧
    (∀ i, loss fr i ≤ 3*θ/2) ∧
    (∀ i, capU θ u w τ r i=0 → θ ≤ loss fr i) := by
  induction r with
  | zero => exact ⟨F0,FHi,FLo⟩
  | succ r ih =>
    obtain ⟨ih₁,ih₂,ih₃⟩ := ih
    let fr := cgRobustFrozen θ u w τ f r
    let fn := cgRobustFrozen θ u w τ f (r+1)
    have E (i : Fin N) (h : 0 < capU θ u w τ r i) : ∀ j, fn i j=capW θ u w τ (r+1) i j := by
      intro j
      simp only [fn,cgRobustFrozen,if_pos h]
    have F (i : Fin N) (h : ¬ 0 < capU θ u w τ r i) : ∀ j, fn i j=fr i j := by
      intro j
      simp only [fn,fr,cgRobustFrozen,if_neg h]
    have aux (g f : Fin N → Fin n → ℝ) (i : Fin N) (h : ∀ j,g i j=f i j) :
        loss g i=loss f i := by
      unfold loss userSum
      simp_rw [h]
    refine ⟨?_,?_,?_⟩
    · intro i j
      by_cases h : 0 < capU θ u w τ r i
      · change 0 ≤ fn i j ∧ fn i j ≤ 1/(n:ℝ)
        rw [E i h j]
        obtain ⟨A,B⟩ := cg_robust_capW_shrinks θ θ0 θ₂ u U0 w τ W0 τ0 τz (r+1) i j
        exact ⟨A,B.trans (W1 i j)⟩
      · change 0 ≤ fn i j ∧ fn i j ≤ 1/(n:ℝ)
        rw [F i h j]
        exact ih₁ i j
    · intro i
      change loss fn i ≤ _
      by_cases h : 0 < capU θ u w τ r i
      · rw [aux fn _ i (E i h)]
        have B := cg_robust_cap_loss_increment np θ θ0 θ₂ u U0 w τ W0 W1 τ0 τz r i
        have C := cg_robust_capU_preserves_loss θ u w τ r i (WL i) h
        linarith
      · rw [aux fn fr i (F i h)]
        exact ih₂ i
    · intro i h
      change θ ≤ loss fn i
      by_cases hh : 0 < capU θ u w τ r i
      · rw [aux fn _ i (E i hh)]
        by_contra! L
        have H : capU θ u w τ (r+1) i=capU θ u w τ r i := by
          simp only [capU,if_pos L]
        exact hh.ne' (H.symm.trans h)
      · rw [aux fn fr i (F i hh)]
        exact ih₃ i (le_antisymm (le_of_not_gt hh) (cg_robust_capU_nonneg θ u w τ r i (U0 i)))

end CondGeoVerif.Supplement
end ReplayedModule26

-- CGFollowupRobustFreezeCompare
section ReplayedModule27
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

def cgRobustWeightDelta {N n : ℕ} (f g : Fin N → Fin n → ℝ) (k : Fin N × Fin n) : ℝ :=
  f k.1 k.2-g k.1 k.2

set_option maxHeartbeats 1500000 in
theorem cg_robust_frozen_round_comparison {N n : ℕ} (Np : 0 < N) (θ : ℝ)
    (θ0 : 0 ≤ θ) (θ₂ : θ ≤ 2)
    (u : Fin N → ℝ) (U : ∀ i, u i=0 ∨ u i=1/(N:ℝ))
    (w τ f : Fin N → Fin n → ℝ)
    (W0 : ∀ i j, 0 ≤ w i j) (τ0 : ∀ i j, 0 ≤ τ i j)
    (τz : ∀ i j, u i=0 → τ i j=0)
    (F : ∀ i, 0 < u i → ∀ j,f i j=w i j)
    (G : Finset (Fin N × Fin n)) (R : ℕ)
    (stop : IsRStop θ u w τ R)
    (dom : cgRobustPairScore u w τ G ≤ cgRobustPairScore u w τ Finset.univ/16) :
    let fr := cgRobustFrozen θ u w τ f R
    let B : Finset (Fin N × Fin n) := Finset.univ \ G
    (∑ k ∈ G,cgRobustWeightDelta f fr k) ≤ ∑ k ∈ B,cgRobustWeightDelta f fr k := by
  intro fr B
  let A (r : ℕ) := cgRobustFrozen θ u w τ f r
  let p (r : ℕ) (k : Fin N × Fin n) := capP θ u w τ r (Prod.fst k) (Prod.snd k)
  let s := cgRobustPairScore u w τ Finset.univ
  let Z (r : ℕ) (S : Finset (Fin N × Fin n)) := ∑ k ∈ S, p r k * τ (Prod.fst k) (Prod.snd k)
  let C := (N:ℝ)*capGamma θ u τ
  have U0 i : 0 ≤ u i := by rcases U i with h|h <;> rw [h] <;> positivity
  have C0 : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (div_nonneg θ0 (by
    linarith [cg_robust_tau_max_nonneg u τ]))
  have pLe r (k : Fin N × Fin n) : p r k ≤ prodW u w (Prod.fst k) (Prod.snd k) := by
    obtain ⟨W,Wl⟩ := cg_robust_capW_shrinks θ θ0 θ₂ u U0 w τ W0 τ0 τz r (Prod.fst k) (Prod.snd k)
    have Ul : capU θ u w τ r (Prod.fst k) ≤ u (Prod.fst k) := by
      rcases cg_robust_capU_value θ u w τ r (Prod.fst k) with h|h
      · rw [h]; exact U0 (Prod.fst k)
      · rw [h]
    exact mul_le_mul Ul Wl W (U0 (Prod.fst k))
  have good r : Z r G ≤ s/16 := (Finset.sum_le_sum (fun k _ =>
    mul_le_mul_of_nonneg_right (pLe r k) (τ0 (Prod.fst k) (Prod.snd k)))).trans dom
  have tb r : Z r G+Z r B=Z r Finset.univ := by
    unfold Z B
    rw [add_comm,Finset.sum_sdiff (Finset.subset_univ G)]
  have total r (rR : r < R) : s/8 < Z r Finset.univ := by
    have H := stop.2 r rR
    simp only [capP,cg_robust_pairing_score] at H
    exact H
  have comp r (rR : r < R) : Z r G ≤ Z r B := by linarith [good r,tb r,total r rR]
  have dec r (S : Finset (Fin N × Fin n)) :
      (∑ k ∈ S,cgRobustWeightDelta (A r) (A (r+1)) k)=C*Z r S := by
    unfold Z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => cg_robust_freeze_decrement Np θ u w τ f r (Prod.fst k) (Prod.snd k) (U _) (fun h => F _ h _)
  have tel r (S : Finset (Fin N × Fin n)) :
      (∑ k ∈ S,cgRobustWeightDelta f (A (r+1)) k) =
      (∑ k ∈ S,cgRobustWeightDelta f (A r) k) + C*Z r S := by
    rw [← dec,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold cgRobustWeightDelta
    ring
  have H (r : ℕ) : r ≤ R →
      (∑ k ∈ G,cgRobustWeightDelta f (A r) k) ≤ ∑ k ∈ B,cgRobustWeightDelta f (A r) k := by
    induction r with
    | zero => intro _; simp [A,cgRobustFrozen,cgRobustWeightDelta]
    | succ r ih =>
      intro rR
      rw [tel r G,tel r B]
      have rR' := Nat.lt_of_succ_le rR
      exact add_le_add (ih rR'.le) (mul_le_mul_of_nonneg_left (comp r rR') C0)
  exact H R le_rfl

end CondGeoVerif.Supplement
end ReplayedModule27

-- CGFollowupRobustDebt
section ReplayedModule28
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

noncomputable def cgRobustDebt {N n : ℕ} (f : Fin N → Fin n → ℝ)
    (Q : Finset (Fin N × Fin n)) : ℝ :=
  ∑ k ∈ Q, ((1/(n:ℝ))-f (Prod.fst k) (Prod.snd k))

theorem cg_robust_row_debt {N n : ℕ} (np : 0 < n) (f : Fin N → Fin n → ℝ) (i : Fin N) :
    (∑ j, ((1/(n:ℝ))-f i j)) = loss f i := by
  have nr : (n:ℝ) ≠ 0 := by exact_mod_cast np.ne'
  unfold loss userSum
  rw [Finset.sum_sub_distrib]
  simp [nr]

theorem cg_robust_good_debt_rows {N n : ℕ} (f : Fin N → Fin n → ℝ)
    (R : Finset (Fin N)) (D : Fin N → Finset (Fin n)) :
    cgRobustDebt f (cgRobustMatched R D) =
      ∑ i ∈ R,∑ j ∈ (Finset.univ \ D i), ((1/(n:ℝ))-f i j) := by
  classical
  have E : cgRobustMatched R D =
      (R ×ˢ (Finset.univ : Finset (Fin n))).filter (fun k => k.2 ∉ D k.1) := by
    ext k
    simp [cgRobustMatched]
  unfold cgRobustDebt
  rw [E,Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp

theorem cg_robust_bad_debt_rows {N n : ℕ} (np : 0 < n) (f : Fin N → Fin n → ℝ)
    (R : Finset (Fin N)) (D : Fin N → Finset (Fin n)) :
    cgRobustDebt f (Finset.univ \ cgRobustMatched R D) =
      (∑ i ∈ Finset.univ \ R,loss f i) +
        ∑ i ∈ R,∑ j ∈ D i, ((1/(n:ℝ))-f i j) := by
  classical
  let G := cgRobustMatched R D
  let F (i : Fin N) (j : Fin n) := 1/(n:ℝ)-f i j
  have E : cgRobustDebt f (Finset.univ \ G)+cgRobustDebt f G = cgRobustDebt f Finset.univ := by
    unfold cgRobustDebt
    exact Finset.sum_sdiff (Finset.subset_univ G)
  have A : cgRobustDebt f Finset.univ = ∑ i,loss f i := by
    unfold cgRobustDebt
    rw [← Finset.univ_product_univ,Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => cg_robust_row_debt np f i
  have L (i : Fin N) : (∑ j ∈ Finset.univ \ D i,F i j) + ∑ j ∈ D i,F i j = loss f i :=
    (Finset.sum_sdiff (Finset.subset_univ (D i))).trans (cg_robust_row_debt np f i)
  have Q : (∑ i ∈ R,∑ j ∈ Finset.univ \ D i,F i j) +
      (∑ i ∈ R,∑ j ∈ D i,F i j) = ∑ i ∈ R,loss f i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => L i)
  have J : (∑ i ∈ Finset.univ \ R,loss f i)+(∑ i ∈ R,loss f i) = ∑ i, loss f i :=
    Finset.sum_sdiff (Finset.subset_univ R)
  have Gt := cg_robust_good_debt_rows f R D
  change cgRobustDebt f (Finset.univ \ G) = _
  change cgRobustDebt f G = ∑ i ∈ R,∑ j ∈ Finset.univ \ D i,F i j at Gt
  change _ = _ + ∑ i ∈ R,∑ j ∈ D i,F i j
  linarith only [E,A,Q,J,Gt]

theorem cg_robust_bad_debt_cap {N n : ℕ} (np : 0 < n) (f : Fin N → Fin n → ℝ)
    (R : Finset (Fin N)) (D : Fin N → Finset (Fin n)) (θ M : ℝ)
    (F0 : ∀ i j, 0 ≤ f i j) (Flo : ∀ i,loss f i ≤ 3*θ/2)
    (Dcap : (∑ i ∈ R,((D i).card:ℝ)) ≤ M*n) :
    cgRobustDebt f (Finset.univ \ cgRobustMatched R D) ≤
      (((Finset.univ : Finset (Fin N)) \ R).card:ℝ)*(3*θ/2) + M := by
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  rw [cg_robust_bad_debt_rows np]
  apply add_le_add
  · exact (Finset.sum_le_sum (fun i _ => Flo i)).trans_eq (by simp)
  · calc
      _ ≤ ∑ i ∈ R, ((D i).card:ℝ)/n := by
        apply Finset.sum_le_sum
        intro i _
        exact (Finset.sum_le_sum (fun j (_ : j∈D i) => sub_le_self _ (F0 i j))).trans_eq (by
          simp [div_eq_mul_inv])
      _ ≤ _ := by rwa [← Finset.sum_div,div_le_iff₀ nr]

end CondGeoVerif.Supplement
end ReplayedModule28

-- CGFollowupRobustDebtState
section ReplayedModule29
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_active_mass_equation {N n : ℕ} (Np : 0 < N)
    (u : Fin N → ℝ) (w : Fin N → Fin n → ℝ)
    (U : ∀ i, u i=0 ∨ u i=1/(N:ℝ)) :
    cgRobustPairMass u w Finset.univ*(N:ℝ) =
      ((active u).card:ℝ)-∑ i ∈ active u, loss w i := by
  classical
  have Nr : 0 < (N:ℝ) := by exact_mod_cast Np
  unfold cgRobustPairMass
  rw [← Finset.univ_product_univ,Finset.sum_product]
  have E (i : Fin N) : (∑ j,prodW u w i j) =
      if i ∈ active u then (1-(loss w i))/(N:ℝ) else 0 := by
    rcases U i with h|h
    · simp [prodW,h,active]
    · have hp : 0 < u i := by rw [h]; positivity
      have A : i ∈ active u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
      simp only [if_pos A,loss,sub_sub_cancel_left,prodW,← Finset.mul_sum,h,one_div,
        inv_mul_eq_div,userSum]
      rw [← Finset.sum_div]
      ring
  simp_rw [E]
  rw [← Finset.sum_filter,← Finset.sum_div,div_mul_cancel₀ _ Nr.ne']
  have A : (Finset.univ.filter fun i => i ∈ active u) = active u := by ext i; simp
  rw [A,Finset.sum_sub_distrib]
  simp

set_option maxHeartbeats 1500000 in
theorem cg_robust_debt_state_bounds {N n : ℕ} (Np : 0 < N) (np : 0 < n)
    (u : Fin N → ℝ) (w f : Fin N → Fin n → ℝ)
    (R : Finset (Fin N)) (D : Fin N → Finset (Fin n)) (θ δ E : ℝ)
    (θδ : 0 < θ-δ)
    (U : ∀ i, u i=0 ∨ u i=1/(N:ℝ))
    (F0 : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1/(n:ℝ))
    (Agree : ∀ i, 0 < u i → ∀ j,f i j=w i j)
    (inactive : ∀ i, u i=0 → θ ≤ loss f i)
    (Dcap : ∀ i ∈ R, ((D i).card:ℝ) ≤ δ*n)
    (comp : cgRobustDebt f (cgRobustMatched R D) ≤
      cgRobustDebt f (Finset.univ \ cgRobustMatched R D))
    (budget : cgRobustDebt f (Finset.univ \ cgRobustMatched R D) ≤ E) :
    (∑ i ∈ active u,loss w i) ≤ 2*E ∧
    1-((((Finset.univ : Finset (Fin N)) \ R).card:ℝ)+E/(θ-δ)+2*E)/(N:ℝ) ≤
      cgRobustPairMass u w Finset.univ := by
  classical
  let G := cgRobustMatched R D
  let A := active u
  let J := (Finset.univ : Finset (Fin N)) \ R
  let T := R \ A
  let b (i : Fin N) (j : Fin n) := 1/(n:ℝ)-f i j
  have b0 i j : 0 ≤ b i j := sub_nonneg.mpr (F0 i j).2
  have loss0 i : 0 ≤ loss f i := by
    rw [← cg_robust_row_debt np f i]
    exact Finset.sum_nonneg fun j _ => b0 i j
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have Nr : 0 < (N:ℝ) := by exact_mod_cast Np
  have Gbd : cgRobustDebt f G ≤ E := comp.trans budget
  have Tbd (i : Fin N) (h : i ∈ T) : θ-δ ≤ ∑ j ∈ Finset.univ \ D i,b i j := by
    have hh := Finset.mem_sdiff.mp h
    have z : u i=0 := by
      rcases U i with z|e
      · exact z
      · exact False.elim (hh.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [e]; positivity⟩))
    have L := inactive i z
    have C : (∑ j ∈ D i,b i j) ≤ δ := by
      calc
        _ ≤ ∑ j ∈ D i,1/(n:ℝ) := Finset.sum_le_sum (fun j _ => sub_le_self _ (F0 i j).1)
        _ = ((D i).card:ℝ)/n := by simp [div_eq_mul_inv]
        _ ≤ _ := (div_le_iff₀ nr).mpr (Dcap i hh.1)
    have S : (∑ j ∈ Finset.univ \ D i,b i j) + ∑ j ∈ D i,b i j = loss f i :=
      (Finset.sum_sdiff (Finset.subset_univ (D i))).trans (cg_robust_row_debt np f i)
    linarith
  have CT : (T.card:ℝ) ≤ E/(θ-δ) := by
    apply (le_div_iff₀ θδ).mpr
    have H := Finset.sum_le_sum (fun i hi => Tbd i hi)
    rw [Finset.sum_const,nsmul_eq_mul] at H
    exact H.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (s:=R) (t:=A))
      (fun i _ _ => Finset.sum_nonneg (fun j _ => b0 i j))).trans
      ((cg_robust_good_debt_rows f R D).symm.le.trans Gbd))
  have sub : (Finset.univ \ A) ⊆ J ∪ T := by
    intro i hi
    by_cases h : i ∈ R
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨h,(Finset.mem_sdiff.mp hi).2⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩))
  have K : ((Finset.univ \ A).card:ℝ) ≤ (J.card:ℝ)+(T.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card sub |>.trans (Finset.card_union_le J T))
  have CA : (N:ℝ) - (J.card:ℝ) - E/(θ-δ) ≤ A.card := by
    have X : ((Finset.univ \ A).card:ℝ) + (A.card:ℝ) = N := by
      have M := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      rw [Finset.card_univ,Fintype.card_fin] at M
      exact_mod_cast M
    linarith
  have Total : (∑ i,loss f i) ≤ 2*E := by
    have split : cgRobustDebt f (Finset.univ \ G) + cgRobustDebt f G = cgRobustDebt f Finset.univ := by
      unfold cgRobustDebt
      exact Finset.sum_sdiff (Finset.subset_univ G)
    have T : cgRobustDebt f Finset.univ = ∑ i,loss f i := by
      unfold cgRobustDebt
      rw [← Finset.univ_product_univ,Finset.sum_product]
      exact Finset.sum_congr rfl fun i _ => cg_robust_row_debt np f i
    linarith only [split,T,Gbd,budget]
  have Aeq : (∑ i ∈ A,loss w i) = ∑ i ∈ A,loss f i := by
    apply Finset.sum_congr rfl
    intro i hi
    have h : 0 < u i := (Finset.mem_filter.mp hi).2
    unfold loss userSum
    simp_rw [Agree i h]
  have AB : (∑ i ∈ A,loss w i) ≤ 2*E := by
    rw [Aeq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun i _ _ => loss0 i)).trans Total
  refine ⟨AB,?_⟩
  have M := cg_robust_active_mass_equation Np u w U
  change cgRobustPairMass u w Finset.univ*(N:ℝ) = (A.card:ℝ)-∑ i ∈ A,loss w i at M
  change 1-((J.card:ℝ)+E/(θ-δ)+2*E)/(N:ℝ) ≤ _
  rw [← div_self Nr.ne',← sub_div,div_le_iff₀ Nr,M]
  linarith only [CA,AB]

end CondGeoVerif.Supplement
end ReplayedModule29

-- CGFollowupRobustBookMassFull
section ReplayedModule30
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1600000 in
theorem cg_robust_book_mass_full {N n d : ℕ} (Np : 0 < N) (np : 0 < n)
    (z x : Fin N → Fin n → Vec d) (B : Finset (Fin N))
    (I : Finset (Fin N × Fin n)) (μ : Vec d) (A K0 K1 α a ε : ℝ)
    (A0 : 0 ≤ A) (K01 : 1 ≤ K0) (KK : 2*K0 ≤ K1)
    (αA : α ≤ A*a) (ap : 0 < a) (εp : 0 < ε) (big : 10*K1*a < ε)
    (small : cgLedgerScale A K1*ε ≤ 1/256)
    (Bbig : (B.card:ℝ) ≤ ε*N)
    (orig : ((Finset.univ.filter fun k : Fin N × Fin n => k.1 ∉ B ∧ x k.1 k.2 ≠ z k.1 k.2).card : ℝ) ≤
      α * N * n)
    (large : (1-a)*((N:ℝ)*n) ≤ I.card)
    (u : Fin N → ℝ) (w f : Fin N → Fin n → ℝ)
    (U : ∀ i, u i=0 ∨ u i=1/(N:ℝ))
    (W : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1/(n:ℝ))
    (F0 : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1/(n:ℝ))
    (Agree : ∀ i, 0 < u i → ∀ j,f i j=w i j)
    (FHi : ∀ i, loss f i ≤ 3*(K1*a/ε)/2)
    (FLo : ∀ i, u i=0 → K1*a/ε ≤ loss f i)
    (comp : cgRobustDebt f (cgRobustMatched (regular K0 a ε z x B I μ) (Dset z x I μ)) ≤
      cgRobustDebt f (Finset.univ \ cgRobustMatched (regular K0 a ε z x B I μ) (Dset z x I μ))) :
    let G := cgRobustMatched (regular K0 a ε z x B I μ) (Dset z x I μ)
    let P := cgRobustPairMass u w Finset.univ
    1-((A+2)+3*cgLedgerBad A K1)*ε ≤ P := by
  intro G P
  classical
  let R := regular K0 a ε z x B I μ
  let D := Dset z x I μ
  let J := (Finset.univ : Finset (Fin N)) \ R
  let θ := K1*a/ε
  let δ := K0*a/ε
  let L := cgLedgerBad A K1
  let E := (N:ℝ)*L*a
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have Nr : 0 < (N:ℝ) := by exact_mod_cast Np
  have K1p : 0 < K1 := by linarith
  have L0 : 0 ≤ L := by dsimp [L,cgLedgerBad]; positivity
  obtain ⟨δp,θp,θh,θδ,aε,rat,sumα,sLL⟩ :=
    cg_robust_ledger_small_coefficients A K0 K1 α a ε A0 K01 KK αA ap εp big
  change 0 < δ at δp
  change 0 < θ at θp
  change 0 < θ-δ at θδ
  change (α+a)/δ ≤ (A+1)*ε at rat
  change L*a/(θ-δ) ≤ L*ε at sLL
  have Jbound : (J.card:ℝ) ≤ (A+2)*ε*N := by
    have H := cg_robust_irregular_card np z x B I μ α a ε K0 δp Bbig orig large
    change (J.card:ℝ) ≤ ε*N+(α+a)*N/δ at H
    have C := mul_le_mul_of_nonneg_right rat Nr.le
    nlinarith only [H,C,show (α+a)*N/δ = ((α+a)/δ)*N by ring]
  have Cn (i : Fin N) (hi : i ∈ R) : i ∉ B :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
  have DC := cg_robust_good_mismatch_count z x B R I μ α a Cn orig large
  have DC' : ∑ i ∈ R,((D i).card:ℝ) ≤ ((A+1)*a*N)*n :=
    DC.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sumα Nr.le) nr.le)
  have Budget : cgRobustDebt f (Finset.univ \ G) ≤ E := by
    have D := cg_robust_bad_debt_cap np f R D θ ((A+1)*a*N) (fun i j => (F0 i j).1) FHi DC'
    apply D.trans
    have H := mul_le_mul_of_nonneg_right Jbound (show 0 ≤ 3*θ/2 by positivity)
    have E' : ((A+2)*ε*N)*(3*θ/2)+(A+1)*a*N=E := by
      dsimp [θ,E,L,cgLedgerBad]
      field_simp [εp.ne']
      <;> ring
    exact (add_le_add H (le_refl _)).trans_eq E'
  have Drow (i : Fin N) (hi : i ∈ R) : ((D i).card:ℝ) ≤ δ*n := (Finset.mem_filter.mp hi).2
  have S := cg_robust_debt_state_bounds Np np u w f R D θ δ E θδ U F0 Agree FLo Drow comp Budget
  apply le_trans _ S.2
  have K : E/(θ-δ) ≤ (N:ℝ)*L*ε := by
    have K' := mul_le_mul_of_nonneg_left sLL Nr.le
    simpa only [E,mul_assoc,mul_div_assoc] using K'
  have V : 2*E ≤ 2*(N:ℝ)*L*ε := by
    have W := mul_le_mul_of_nonneg_left aε (show 0 ≤ 2*(N:ℝ)*L by positivity)
    dsimp [E]
    nlinarith only [W]
  have B : (((J.card:ℝ)+E/(θ-δ)+2*E)/(N:ℝ)) ≤ ((A+2)+3*L)*ε := by
    apply (div_le_iff₀ Nr).mpr
    nlinarith only [Jbound,K,V]
  change 1-((A+2)+3*L)*ε ≤ 1-(((J.card:ℝ)+E/(θ-δ)+2*E)/(N:ℝ))
  linarith
end CondGeoVerif.Supplement
end ReplayedModule30

-- CGFollowupRobustBookState
section ReplayedModule31
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1600000 in
theorem cg_robust_book_state {N n d : ℕ} (Np : 0 < N) (np : 0 < n)
    (z x : Fin N → Fin n → Vec d) (B : Finset (Fin N))
    (I : Finset (Fin N × Fin n)) (μ : Vec d) (A K0 K1 α a ε : ℝ)
    (A0 : 0 ≤ A) (K01 : 1 ≤ K0) (KK : 2*K0 ≤ K1)
    (αA : α ≤ A*a) (ap : 0 < a) (εp : 0 < ε) (big : 10*K1*a < ε)
    (small : cgLedgerScale A K1*ε ≤ 1/256)
    (Bbig : (B.card:ℝ) ≤ ε*N)
    (orig : ((Finset.univ.filter fun k : Fin N × Fin n => k.1 ∉ B ∧ x k.1 k.2 ≠ z k.1 k.2).card : ℝ) ≤
      α * N * n)
    (large : (1-a)*((N:ℝ)*n) ≤ I.card)
    (u : Fin N → ℝ) (w f : Fin N → Fin n → ℝ)
    (U : ∀ i, u i=0 ∨ u i=1/(N:ℝ))
    (W : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1/(n:ℝ))
    (F0 : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1/(n:ℝ))
    (Agree : ∀ i, 0 < u i → ∀ j,f i j=w i j)
    (FHi : ∀ i, loss f i ≤ 3*(K1*a/ε)/2)
    (FLo : ∀ i, u i=0 → K1*a/ε ≤ loss f i)
    (comp : cgRobustDebt f (cgRobustMatched (regular K0 a ε z x B I μ) (Dset z x I μ)) ≤
      cgRobustDebt f (Finset.univ \ cgRobustMatched (regular K0 a ε z x B I μ) (Dset z x I μ))) :
    let G := cgRobustMatched (regular K0 a ε z x B I μ) (Dset z x I μ)
    let P := cgRobustPairMass u w Finset.univ
    (∑ i ∈ active u, loss w i) ≤ (N:ℝ)*(2*cgLedgerBad A K1)*a ∧
    (1/2:ℝ) ≤ P ∧ cgRobustPairMass u w (Finset.univ \ G) ≤ P/64 := by
  intro G P
  classical
  let R := regular K0 a ε z x B I μ
  let D := Dset z x I μ
  let J := (Finset.univ : Finset (Fin N)) \ R
  let θ := K1*a/ε
  let δ := K0*a/ε
  let L := cgLedgerBad A K1
  let E := (N:ℝ)*L*a
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have Nr : 0 < (N:ℝ) := by exact_mod_cast Np
  have K1p : 0 < K1 := by linarith
  have L0 : 0 ≤ L := by dsimp [L,cgLedgerBad]; positivity
  obtain ⟨δp,θp,θh,θδ,aε,rat,sumα,sLL⟩ :=
    cg_robust_ledger_small_coefficients A K0 K1 α a ε A0 K01 KK αA ap εp big
  change 0 < δ at δp
  change 0 < θ at θp
  change 0 < θ-δ at θδ
  change (α+a)/δ ≤ (A+1)*ε at rat
  change L*a/(θ-δ) ≤ L*ε at sLL
  have Jbound : (J.card:ℝ) ≤ (A+2)*ε*N := by
    have H := cg_robust_irregular_card np z x B I μ α a ε K0 δp Bbig orig large
    change (J.card:ℝ) ≤ ε*N+(α+a)*N/δ at H
    have C := mul_le_mul_of_nonneg_right rat Nr.le
    nlinarith only [H,C,show (α+a)*N/δ = ((α+a)/δ)*N by ring]
  have Cn (i : Fin N) (hi : i ∈ R) : i ∉ B :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
  have DC := cg_robust_good_mismatch_count z x B R I μ α a Cn orig large
  have DC' : ∑ i ∈ R,((D i).card:ℝ) ≤ ((A+1)*a*N)*n :=
    DC.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sumα Nr.le) nr.le)
  have Budget : cgRobustDebt f (Finset.univ \ G) ≤ E := by
    have D := cg_robust_bad_debt_cap np f R D θ ((A+1)*a*N) (fun i j => (F0 i j).1) FHi DC'
    apply D.trans
    have H := mul_le_mul_of_nonneg_right Jbound (show 0 ≤ 3*θ/2 by positivity)
    have E' : ((A+2)*ε*N)*(3*θ/2)+(A+1)*a*N=E := by
      dsimp [θ,E,L,cgLedgerBad]
      field_simp [εp.ne']
      <;> ring
    exact (add_le_add H (le_refl _)).trans_eq E'
  have Drow (i : Fin N) (hi : i ∈ R) : ((D i).card:ℝ) ≤ δ*n := (Finset.mem_filter.mp hi).2
  have S := cg_robust_debt_state_bounds Np np u w f R D θ δ E θδ U F0 Agree FLo Drow comp Budget
  have M : (1/2:ℝ) ≤ P := by
    apply le_trans _ S.2
    have F : 0 ≤ (2*A+3)*ε := by positivity
    have H : ((A+2)+3*L)*ε ≤ 1/256 := by
      change ((A+2)+3*L+(2*A+3))*ε ≤ 1/256 at small
      nlinarith only [small,F]
    have K : E/(θ-δ) ≤ (N:ℝ)*L*ε := by
      have K' := mul_le_mul_of_nonneg_left sLL Nr.le
      simpa only [E,mul_assoc,mul_div_assoc] using K'
    have V : 2*E ≤ 2*(N:ℝ)*L*ε := by
      have W := mul_le_mul_of_nonneg_left aε (show 0 ≤ 2*(N:ℝ)*L by positivity)
      dsimp [E]
      nlinarith only [W]
    have B : (((J.card:ℝ)+E/(θ-δ)+2*E)/(N:ℝ)) ≤ 1/256 := by
      apply (div_le_iff₀ Nr).mpr
      have Q := mul_le_mul_of_nonneg_right H Nr.le
      nlinarith only [Jbound,K,V,Q]
    change (1/2:ℝ) ≤ 1-(((J.card:ℝ)+E/(θ-δ)+2*E)/(N:ℝ))
    linarith
  refine ⟨S.1.trans_eq (by dsimp [E,L]; ring),M,?_⟩
  have F := cg_robust_fixed_bad_mass Np np z x B I μ α a ε K0 Bbig δp orig large u w U W
  have X : (α+a) ≤ (A+1)*ε := sumα.trans (mul_le_mul_of_nonneg_left aε (by positivity))
  have Y : (2*A+3)*ε ≤ 1/256 := by
    change ((A+2)+3*L+(2*A+3))*ε ≤ 1/256 at small
    nlinarith only [small,show 0 ≤ ((A+2)+3*L)*ε by positivity]
  change cgRobustPairMass u w (Finset.univ \ G) ≤ P/64
  apply F.trans
  change ε+(α+a)/δ+(α+a) ≤ P/64
  nlinarith only [rat,X,Y,M]

end CondGeoVerif.Supplement
end ReplayedModule31

-- CGFollowupRobustBookRun
section ReplayedModule32
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_debt_change {N n : ℕ} (f g : Fin N → Fin n → ℝ)
    (Q : Finset (Fin N × Fin n)) :
    cgRobustDebt g Q = cgRobustDebt f Q + ∑ k ∈ Q, cgRobustWeightDelta f g k := by
  unfold cgRobustDebt
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by unfold cgRobustWeightDelta; ring

set_option maxHeartbeats 2000000 in
/-- The soft-weight account remains bounded on every prefix. Dead rows
are frozen at the crossing step, so later inner shrinkage is never charged. -/
theorem cg_robust_book_prefix {N n d : ℕ} (Np : 0 < N) (np : 0 < n) (dp : 0 < d)
    (z x : Fin N → Fin n → Vec d) (B : Finset (Fin N))
    (I : Finset (Fin N × Fin n)) (μ : Vec d) (A K0 K1 α a ε Δ CQ : ℝ)
    (A0 : 0 ≤ A) (K01 : 1 ≤ K0) (KK : 2*K0 ≤ K1)
    (αA : α ≤ A*a) (ap : 0 < a) (εp : 0 < ε) (big : 10*K1*a < ε)
    (small : cgLedgerScale A K1*ε ≤ 1/256)
    (Bbig : (B.card:ℝ) ≤ ε*N) (CQ64 : (64:ℝ) ≤ CQ)
    (orig : ((Finset.univ.filter fun k : Fin N × Fin n => k.1 ∉ B ∧ x k.1 k.2 ≠ z k.1 k.2).card : ℝ) ≤
      α * N * n)
    (large : (1-a)*((N:ℝ)*n) ≤ I.card) (Ipos : I.Nonempty)
    (S : IsStable (fun k : Fin N × Fin n => z k.1 k.2) I a Δ μ 1)
    (tr : Stage1Traj N n) (K : ℕ) (P : IsStage1Prefix x ε a (kappaP a Δ) CQ K1 tr K) :
    let G := cgRobustMatched (regular K0 a ε z x B I μ) (Dset z x I μ)
    let θ := K1*a/ε
    ∀ t ≤ K*epochLen d, ∃ f : Fin N → Fin n → ℝ,
      (∀ i j, 0 ≤ f i j ∧ f i j ≤ 1/(n:ℝ)) ∧
      (∀ i, 0 < tr.u t i → ∀ j,f i j=tr.w t i j) ∧
      (∀ i, loss f i ≤ 3*θ/2) ∧
      (∀ i, tr.u t i=0 → θ ≤ loss f i) ∧
      cgRobustDebt f G ≤ cgRobustDebt f (Finset.univ \ G) := by
  intro G θ t
  let L := epochLen d
  have Lp : 0 < L := cg_robust_epoch_len_pos d dp
  have Nr : 0 < (N:ℝ) := by exact_mod_cast Np
  obtain ⟨_,θp,θh,_,_,_,_,_⟩ :=
    cg_robust_ledger_small_coefficients A K0 K1 α a ε A0 K01 KK αA ap εp big
  change 0 < θ at θp
  change θ≤1/10 at θh
  have θ₂ : θ ≤ 2 := by linarith
  have WI := cg_robust_stage_weight_invariants np dp x ε a (kappaP a Δ) CQ K1 tr K P θp θ₂
  induction t with
  | zero =>
    intro _
    let f : Fin N → Fin n → ℝ := fun _ _ => 1/(n:ℝ)
    have E : ∀ i, loss f i=0 := by
      intro i
      rw [← cg_robust_row_debt np f i]
      simp [f]
    refine ⟨f,fun _ _ => ⟨by positivity,le_rfl⟩,?_,?_,?_,?_⟩
    · intro i _ j
      rw [P.2.1]
    · intro i; rw [E]; positivity
    · intro i h
      rw [P.1] at h
      have d : 0 < (1:ℝ)/(N:ℝ) := by positivity
      exact False.elim (d.ne' h)
    · simp [cgRobustDebt,f]
  | succ t ih =>
    intro ht
    have th : t < K*L := Nat.lt_of_succ_le ht
    obtain ⟨f,F0,Fmatch,FHi,FLo,Fcomp⟩ := ih th.le
    obtain ⟨U,W,WL⟩ := WI t th.le
    let k := t/L
    have kK : k < K := (Nat.div_lt_iff_lt_mul Lp).mpr th
    have lo : k*L ≤ t := Nat.div_mul_le_self t L
    have hi : t < (k+1)*L := (Nat.div_lt_iff_lt_mul Lp).mp (Nat.lt_succ_self k)
    obtain ⟨_,boundΛ,JJ⟩ := P.2.2 k kK
    obtain ⟨scores,zeros,yes,no⟩ := JJ t lo hi
    by_cases h : tr.Updated d t
    · obtain ⟨stop,uEq,wEq⟩ := yes h
      have X := cg_robust_book_state Np np z x B I μ A K0 K1 α a ε A0 K01 KK αA ap εp big small
        Bbig orig large (tr.u t) (tr.w t) f U W F0 Fmatch FHi FLo Fcomp
      have Dom := cg_robust_updated_approx_dominance Np np dp x z I μ a Δ CQ ap.le Ipos S tr k t rfl
        U W scores h boundΛ CQ64 G
        (cg_robust_matched_agrees z x _ I μ) X.2.1 X.2.2
      have U0 i : 0 ≤ tr.u t i := by
        rcases U i with h|h <;> rw [h] <;> positivity
      let g := cgRobustFrozen θ (tr.u t) (tr.w t) (tr.τ t) f (tr.rstop t)
      have V := cg_robust_frozen_invariant np θ θp.le θ₂ (tr.u t) U0 (tr.w t) (tr.τ t) f
        (fun i j => (W i j).1) (fun i j => (W i j).2) scores.1 zeros WL F0 Fmatch FHi FLo (tr.rstop t)
      have C := cg_robust_frozen_round_comparison Np θ θp.le θ₂ (tr.u t) U (tr.w t) (tr.τ t) f
        (fun i j => (W i j).1) scores.1 zeros Fmatch G (tr.rstop t) stop Dom
      refine ⟨g,V.1,?_,V.2.1,?_,?_⟩
      · intro i hg j
        rw [uEq] at hg
        rw [wEq]
        exact cg_robust_frozen_active θ (tr.u t) (tr.w t) (tr.τ t) f (tr.rstop t) i j
          (U0 i) (fun hh => Fmatch i hh j) hg
      · intro i hz
        rw [uEq] at hz
        exact V.2.2 i hz
      · rw [cg_robust_debt_change f g G,cg_robust_debt_change f g (Finset.univ \ G)]
        exact add_le_add Fcomp C
    · obtain ⟨uEq,wEq⟩ := no h
      rw [uEq,wEq]
      exact ⟨f,F0,Fmatch,FHi,FLo,Fcomp⟩

end CondGeoVerif.Supplement
end ReplayedModule32

-- CGFollowupRobustRepCard
section ReplayedModule33
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_rep_complement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R A J : Finset ι) :
    (Fintype.card ι : ℝ)-((R∩A∩J).card:ℝ) ≤
      ((Finset.univ \ R).card:ℝ)+((Finset.univ \ A).card:ℝ)+((Finset.univ \ J).card:ℝ) := by
  let T := R∩A∩J
  have s : (Finset.univ \ T) ⊆ ((Finset.univ \ R) ∪ (Finset.univ \ A)) ∪ (Finset.univ \ J) := by
    intro i hi
    have N : i ∉ T := (Finset.mem_sdiff.mp hi).2
    by_cases h : i ∈ R
    · by_cases a : i ∈ A
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun j => N (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h,a⟩,j⟩)⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,a⟩))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩))))
  have E : ((Finset.univ \ T).card : ℝ)+(T.card:ℝ) = Fintype.card ι := by
    have J := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    rw [Finset.card_univ] at J
    exact_mod_cast J
  have L : ((Finset.univ \ T).card:ℝ) ≤
      ((Finset.univ \ R).card:ℝ)+((Finset.univ \ A).card:ℝ)+((Finset.univ \ J).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card s |>.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)))
  change (Fintype.card ι:ℝ)-(T.card:ℝ) ≤ _
  linarith

theorem cg_robust_active_card_of_mass {N n : ℕ} (Np : 0 < N) (np : 0 < n)
    (u : Fin N → ℝ) (w : Fin N → Fin n → ℝ) (b : ℝ)
    (U : ∀ i, u i=0 ∨ u i=1/(N:ℝ))
    (W : ∀ i j, w i j ≤ 1/(n:ℝ)) (P : 1-b ≤ cgRobustPairMass u w Finset.univ) :
    (((Finset.univ : Finset (Fin N)) \ active u).card:ℝ) ≤ b*N := by
  have Nr : 0 < (N:ℝ) := by exact_mod_cast Np
  have nr : (n:ℝ) ≠ 0 := by exact_mod_cast np.ne'
  have Z i : 0 ≤ loss w i := by
    rw [← cg_robust_row_debt np w i]
    exact Finset.sum_nonneg fun j _ => sub_nonneg.mpr (W i j)
  have D := Finset.sum_nonneg (fun i (_ : i ∈ active u) => Z i)
  have E := cg_robust_active_mass_equation Np u w U
  have H := mul_le_mul_of_nonneg_right P Nr.le
  rw [E] at H
  have Q : (((Finset.univ : Finset (Fin N)) \ active u).card:ℝ)+(active u).card = N := by
    have J := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (active u))
    rw [Finset.card_univ,Fintype.card_fin] at J
    exact_mod_cast J
  nlinarith only [D,H,Q]

end CondGeoVerif.Supplement
end ReplayedModule33

-- CGFollowupRobustTrimNorm
section ReplayedModule34
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Covariance control over a finite population gives a bound on the vector
sum over any subset, without any dependence on dimension. -/
theorem cg_robust_norm_sum_subset
    (x : ι → E) (S D : Finset ι) (hDS : D ⊆ S) (B : ℝ)
    (cov : ∀ u : E, ‖u‖ = 1 → ∑ i ∈ S, (inner ℝ u (x i))^2 ≤ B) :
    ‖∑ i ∈ D, x i‖ ≤ Real.sqrt B * Real.sqrt (D.card : ℝ) := by
  let y : E := ∑ i ∈ D, x i
  change ‖y‖ ≤ _
  by_cases hz : y = 0
  · rw [hz,norm_zero]; positivity
  have yp : 0 < ‖y‖ := norm_pos_iff.mpr hz
  let u := ‖y‖⁻¹ • y
  have un : ‖u‖ = 1 := by
    simp [u,norm_smul,Real.norm_eq_abs,abs_of_nonneg yp.le,inv_mul_cancel₀ yp.ne']
  have uy : inner ℝ u y = ‖y‖ := by
    rw [show u = ‖y‖⁻¹ • y by rfl,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  have L : (∑ i ∈ D, (inner ℝ u (x i))^2) ≤ B :=
    (Finset.sum_le_sum_of_subset_of_nonneg hDS (fun i _ _ => sq_nonneg _)).trans (cov u un)
  have C := Real.sum_mul_le_sqrt_mul_sqrt D (fun i => inner ℝ u (x i)) (fun _ => 1)
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul] at C
  have eq : ‖y‖ = ∑ i ∈ D, inner ℝ u (x i) := by rw [← uy]; exact inner_sum _ _ _
  rw [eq]
  exact C.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt L) (Real.sqrt_nonneg _))

/-- If the population is centered, removing a set of indices displaces the
mean of the retained set by at most the scaled bound on the removed sum. -/
theorem cg_robust_norm_trimmed_mean [DecidableEq ι]
    (x : ι → E) (S K : Finset ι) (hKS : K ⊆ S) (B : ℝ)
    (center : ∑ i ∈ S, x i = 0)
    (cov : ∀ u : E, ‖u‖ = 1 → ∑ i ∈ S, (inner ℝ u (x i))^2 ≤ B) :
    ‖(K.card : ℝ)⁻¹ • ∑ i ∈ K, x i‖ ≤
      (K.card : ℝ)⁻¹ * (Real.sqrt B * Real.sqrt ((S \ K).card : ℝ)) := by
  have E : ∑ i ∈ K, x i = -(∑ i ∈ S \ K, x i) := by
    apply eq_neg_of_add_eq_zero_left
    simpa [add_comm,center] using (Finset.sum_sdiff hKS : (∑ i ∈ S \ K, x i) + ∑ i ∈ K, x i = ∑ i ∈ S,x i)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),E,norm_neg]
  exact mul_le_mul_of_nonneg_left (cg_robust_norm_sum_subset x S (S \ K) Finset.sdiff_subset B cov) (by positivity)

end CondGeoVerif.Supplement
end ReplayedModule34

-- CGFollowupRobustOverlap
section ReplayedModule35
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement
variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def cgRobustSubsetMean (x : ι → E) (S : Finset ι) : E :=
    (S.card : ℝ)⁻¹ • ∑ i ∈ S, x i

theorem cg_robust_center_subset_mean (x : ι → E) (S : Finset ι) :
    ∑ i ∈ S, (x i - cgRobustSubsetMean x S) = 0 := by
  by_cases h : S = ∅
  · simp [h]
  have C : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,cgRobustSubsetMean]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ C,one_smul,sub_self]

theorem cg_robust_subset_mean_sub_const (x : ι → E) (T : Finset ι) (h : T.Nonempty)
    (a : E) :
    cgRobustSubsetMean (fun i => x i - a) T = cgRobustSubsetMean x T - a := by
  have C : (T.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr h)
  simp only [cgRobustSubsetMean,Finset.sum_sub_distrib,Finset.sum_const,smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ C,one_smul]

theorem cg_robust_restrict_mean (x : ι → E) (S T : Finset ι) (hTS : T ⊆ S)
    (hT : T.Nonempty) (B : ℝ)
    (cov : ∀ u : E, ‖u‖ = 1 →
      ∑ i ∈ S, (inner ℝ u (x i - cgRobustSubsetMean x S))^2 ≤ B) :
    ‖cgRobustSubsetMean x T - cgRobustSubsetMean x S‖ ≤
      (T.card : ℝ)⁻¹ * (Real.sqrt B * Real.sqrt ((S \ T).card : ℝ)) := by
  rw [← cg_robust_subset_mean_sub_const x T hT]
  exact cg_robust_norm_trimmed_mean _ S T hTS B (cg_robust_center_subset_mean x S) cov

/-- Two partially observed populations that agree on their nonempty overlap
cannot have far-apart means if both have bounded directional variance. -/
theorem cg_robust_mean_of_agreeing_overlap (x y : ι → E)
    (S U T : Finset ι) (hTS : T ⊆ S) (hTU : T ⊆ U) (hT : T.Nonempty)
    (B C : ℝ) (agree : ∀ i ∈ T, x i = y i)
    (cx : ∀ u : E, ‖u‖ = 1 → ∑ i ∈ S, (inner ℝ u (x i - cgRobustSubsetMean x S))^2 ≤ B)
    (cy : ∀ u : E, ‖u‖ = 1 → ∑ i ∈ U, (inner ℝ u (y i - cgRobustSubsetMean y U))^2 ≤ C) :
    ‖cgRobustSubsetMean x S - cgRobustSubsetMean y U‖ ≤
      (T.card : ℝ)⁻¹ * (Real.sqrt B * Real.sqrt ((S \ T).card : ℝ) +
        Real.sqrt C * Real.sqrt ((U \ T).card : ℝ)) := by
  have O : cgRobustSubsetMean x T = cgRobustSubsetMean y T := by
    unfold cgRobustSubsetMean
    rw [Finset.sum_congr rfl agree]
  have X := cg_robust_restrict_mean x S T hTS hT B cx
  have Y := cg_robust_restrict_mean y U T hTU hT C cy
  rw [O] at X
  rw [norm_sub_rev] at X
  calc
    _ ≤ ‖cgRobustSubsetMean x S - cgRobustSubsetMean y T‖ +
      ‖cgRobustSubsetMean y T - cgRobustSubsetMean y U‖ := by simpa only [dist_eq_norm] using dist_triangle (cgRobustSubsetMean x S) (cgRobustSubsetMean y T) (cgRobustSubsetMean y U)
    _ ≤ _ := (add_le_add X Y).trans_eq (by ring)
end CondGeoVerif.Supplement
end ReplayedModule35

-- CGFollowupRobustRepMoments
section ReplayedModule36
open DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_stable_scalar_second {ι : Type*} {d : ℕ}
    (z : ι → Vec d) (J : Finset ι) (m u : Vec d) (e Δ s : ℝ)
    (Jp : J.Nonempty) (e0 : 0 ≤ e)
    (St : IsStable z J e Δ m (s • 1)) :
    (J.card:ℝ)⁻¹*∑ i ∈ J,(inner ℝ u (z i-m))^2 ≤ (s+Δ^2/e)*‖u‖^2 := by
  have B : (1-e)*(J.card:ℝ) ≤ J.card := by
    nlinarith [mul_nonneg e0 (Nat.cast_nonneg (α:=ℝ) J.card)]
  let L : Vec d →L[ℝ] Vec d := Matrix.toEuclideanCLM (𝕜 := ℝ) (momentOn z J m - s • 1)
  have Ln : ‖L‖ ≤ Δ^2/e := (St J (Subset.rfl) Jp B).2
  have hL : inner ℝ u (L u) ≤ (Δ^2/e)*‖u‖^2 := by
    calc
      _ ≤ ‖u‖*‖L u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖*(‖L‖*‖u‖) := mul_le_mul_of_nonneg_left (L.le_opNorm u) (norm_nonneg _)
      _ = ‖L‖*‖u‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right Ln (sq_nonneg _)
  have E : L u = Matrix.toEuclideanCLM (𝕜 := ℝ) (momentOn z J m) u - s • u := by
    simp [L,map_sub,map_one,ContinuousLinearMap.one_def]
  rw [E,inner_sub_right,real_inner_smul_right,cg_robust_momentOn_re_test,real_inner_self_eq_norm_sq] at hL
  linarith

theorem cg_robust_finset_variance_center {ι : Type*} {d : ℕ}
    (z : ι → Vec d) (H : Finset ι) (Hp : H.Nonempty) (m u : Vec d) :
    (∑ i ∈ H,(inner ℝ u (z i-meanOn z H))^2) ≤ ∑ i ∈ H,(inner ℝ u (z i-m))^2 := by
  let c := inner ℝ u (meanOn z H-m)
  let p (i : ι) := inner ℝ u (z i-m)
  have C : (H.card:ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr Hp
  have E : (H.card:ℝ)*c = ∑ i ∈ H,p i := by
    simp only [c,p,meanOn,inner_sub_right,real_inner_smul_right,inner_sum,
      Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ C,one_mul]
  have F i : inner ℝ u (z i-meanOn z H)=p i-c := by
    simp [p,c,inner_sub_right]
  simp_rw [F]
  calc
    _ = ∑ i ∈ H,((p i)^2-(2*c)*p i+c^2) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = (∑ i ∈ H,(p i)^2)-(2*c)*(∑ i ∈ H,p i)+(H.card:ℝ)*c^2 := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,
        Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [← E]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) H.card) (sq_nonneg c)]

theorem cg_robust_meanOn_sub_seq {ι : Type*} {d : ℕ}
    (x z : ι → Vec d) (H : Finset ι) :
    meanOn x H-meanOn z H = (H.card:ℝ)⁻¹ • ∑ i ∈ H,(x i-z i) := by
  simp only [meanOn,Finset.sum_sub_distrib,smul_sub]

theorem cg_robust_meanOn_sub_center {ι : Type*} {d : ℕ}
    (x : ι → Vec d) (H : Finset ι) (Hp : H.Nonempty) (m : Vec d) :
    meanOn x H-m = (H.card:ℝ)⁻¹ • ∑ i ∈ H,(x i-m) := by
  classical
  exact (cg_robust_subset_mean_sub_const x H Hp m).symm

theorem cg_robust_trunc_mean_stable {N n d : ℕ} (Np : 0 < N) (np : 0 < n)
    (z : Fin N → Fin n → Vec d) (I : Finset (Fin N × Fin n)) (μ : Vec d)
    (a Δ : ℝ) (a0 : 0 ≤ a) (Ipos : I.Nonempty)
    (S : IsStable (fun k : Fin N × Fin n => z k.1 k.2) I a Δ μ 1) :
    ‖ztrMean z I μ-μ‖ ≤ Δ := by
  classical
  have Nr : 0 < (N:ℝ) := by exact_mod_cast Np
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  let m := (N:ℝ)*n
  have mp : 0 < m := mul_pos Nr nr
  have Ir : 0 < (I.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr Ipos
  have Ic : (I.card:ℝ) ≤ m := by
    dsimp [m]
    have H := Finset.card_le_univ I
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at H
    exact_mod_cast H
  have B : (1-a)*(I.card:ℝ) ≤ I.card := by nlinarith [mul_nonneg a0 Ir.le]
  have M := (S I (Subset.rfl) Ipos B).1
  let x (k : Fin N × Fin n) := z k.1 k.2
  let y (k : Fin N × Fin n) := ztr z I μ k.1 k.2
  have n0 : (Finset.univ : Finset (Fin N × Fin n)).Nonempty := ⟨(⟨0,Np⟩,⟨0,np⟩),Finset.mem_univ _⟩
  have T : ztrMean z I μ = meanOn y Finset.univ := by
    unfold ztrMean ztrBatch meanOn
    simp only [← Finset.smul_sum,smul_smul,← mul_inv,Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin,Nat.cast_mul]
    rw [← Finset.univ_product_univ,Finset.sum_product]
  have C : (∑ i,(y i-μ)) = ∑ i ∈ I,(x i-μ) := by
    have H i : y i-μ = if i ∈ I then x i-μ else 0 := by
      rcases i with ⟨i,j⟩
      by_cases h : (i,j) ∈ I <;> simp [y,ztr,x,h]
    simp_rw [H]
    rw [← Finset.sum_filter]
    congr 1; ext i; simp
  rw [T,cg_robust_meanOn_sub_center y Finset.univ n0 μ,C]
  have E : ‖∑ i ∈ I,(x i-μ)‖ ≤ (I.card:ℝ)*Δ := by
    change ‖meanOn x I-μ‖ ≤ Δ at M
    rw [cg_robust_meanOn_sub_center x I Ipos μ,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Ir),
      inv_mul_eq_div,div_le_iff₀ Ir] at M
    simpa only [mul_comm] using M
  have Δ0 : 0 ≤ Δ := (norm_nonneg _).trans M
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
  change ‖m⁻¹ • ∑ i ∈ I,(x i-μ)‖ ≤ Δ
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr mp),inv_mul_eq_div,div_le_iff₀ mp]
  exact E.trans ((mul_le_mul_of_nonneg_right Ic Δ0).trans_eq (mul_comm _ _))

end CondGeoVerif.Supplement
end ReplayedModule36

-- CGFollowupRobustRepReference
section ReplayedModule37
open DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
theorem cg_robust_kept_reference {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ}
    (z : ι → Vec d) (m : Vec d) (H J : Finset ι) (hHJ : H ⊆ J)
    (ε ρ CS CH : ℝ) (εp : 0 < ε) (ρ0 : 0 ≤ ρ) (CS0 : 0 ≤ CS) (CH0 : 0 ≤ CH)
    (Hlarge : (Fintype.card ι : ℝ)/2 ≤ H.card)
    (Hloss : (Fintype.card ι : ℝ)-(H.card:ℝ) ≤ CH*ε*Fintype.card ι)
    (St : IsStable z J (ε/4) (CS*ρ) m ((ρ^2/ε) • 1)) :
    ‖meanOn z H-m‖ ≤ (2*(CS+Real.sqrt ((1+4*CS^2)*CH)))*ρ ∧
    ∀ u : Vec d, ‖u‖=1 →
      (H.card:ℝ)⁻¹*∑ i ∈ H,(inner ℝ u (z i-m))^2 ≤
        (2*(1+4*CS^2))*(ρ^2/ε) := by
  let N := (Fintype.card ι:ℝ)
  let Q : ℝ := 1+4*CS^2
  let W := Q*(ρ^2/ε)
  have Np : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have Hp : 0 < (H.card:ℝ) := (by positivity : 0 < N/2).trans_le Hlarge
  have Jl : (H.card:ℝ) ≤ J.card := by exact_mod_cast Finset.card_le_card hHJ
  have Jp : 0 < (J.card:ℝ) := Hp.trans_le Jl
  have Hpn : H.Nonempty := Finset.card_pos.mp (by exact_mod_cast Hp)
  have Jpn : J.Nonempty := Finset.card_pos.mp (by exact_mod_cast Jp)
  have JN : (J.card:ℝ) ≤ N := by dsimp [N]; exact_mod_cast Finset.card_le_univ J
  have W0 : 0 ≤ W := by dsimp [W,Q]; positivity
  have HN : N/(H.card:ℝ) ≤ 2 := (div_le_iff₀ Hp).mpr (by linarith)
  have Qcov (u : Vec d) (un : ‖u‖=1) :
      ∑ i ∈ J,(inner ℝ u (z i-m))^2 ≤ N*W := by
    have B := cg_robust_stable_scalar_second z J m u (ε/4) (CS*ρ) (ρ^2/ε) Jpn (by positivity) St
    rw [un,one_pow,mul_one,inv_mul_eq_div,div_le_iff₀ Jp] at B
    have E : ρ^2/ε+(CS*ρ)^2/(ε/4)=W := by
      dsimp [W,Q]
      field_simp [εp.ne']
      <;> ring
    rw [E] at B
    exact B.trans ((mul_le_mul_of_nonneg_left JN W0).trans_eq (mul_comm _ _))
  constructor
  · have L : (1-ε/4)*(J.card:ℝ) ≤ J.card := by
      nlinarith [mul_nonneg (show 0 ≤ ε/4 by positivity) Jp.le]
    have M := (St J (Subset.rfl) Jpn L).1
    rw [cg_robust_meanOn_sub_center z J Jpn m,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Jp),
      inv_mul_eq_div,div_le_iff₀ Jp] at M
    have M' : ‖∑ i ∈ J,(z i-m)‖ ≤ CS*ρ*N :=
      M.trans (mul_le_mul_of_nonneg_left JN (by positivity))
    have D : ((J \ H).card:ℝ) ≤ CH*ε*N := by
      have E : ((J \ H).card:ℝ)+(H.card:ℝ) = J.card := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hHJ
      linarith
    have Hsum := cg_robust_norm_sum_subset (fun i => z i-m) J (J \ H) Finset.sdiff_subset (N*W) Qcov
    have Hcut := Hsum.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt D) (Real.sqrt_nonneg _))
    let g := Real.sqrt (Q*CH)
    have G0 : 0 ≤ g := Real.sqrt_nonneg _
    have E : Real.sqrt (N*W)*Real.sqrt (CH*ε*N) = N*g*ρ := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ N*W)]
      have A : (N*W)*(CH*ε*N) = (N*ρ)^2*(Q*CH) := by
        dsimp [W]; field_simp [εp.ne'] <;> ring
      rw [A,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
      ring
    rw [E] at Hcut
    rw [cg_robust_meanOn_sub_center z H Hpn m,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Hp)]
    have split : (∑ i ∈ H,(z i-m)) = (∑ i ∈ J,(z i-m))-(∑ i ∈ J \ H,(z i-m)) := by
      have V := Finset.sum_sdiff hHJ (f:=fun i => z i-m)
      rw [← V]
      abel
    rw [split,inv_mul_eq_div,div_le_iff₀ Hp]
    have K := (norm_sub_le _ _).trans (add_le_add M' Hcut)
    change _ ≤ (2*(CS+g))*ρ*(H.card:ℝ)
    have X := mul_le_mul_of_nonneg_right (show N ≤ 2*(H.card:ℝ) by linarith)
      (show 0 ≤ (CS+g)*ρ by positivity)
    exact K.trans (by nlinarith only [X])
  · intro u un
    have Hcov : (∑ i ∈ H,(inner ℝ u (z i-m))^2) ≤ N*W :=
      (Finset.sum_le_sum_of_subset_of_nonneg hHJ (fun i _ _ => sq_nonneg _)).trans (Qcov u un)
    rw [inv_mul_eq_div,div_le_iff₀ Hp]
    apply Hcov.trans
    have M := mul_le_mul_of_nonneg_right (show N ≤ 2*(H.card:ℝ) by linarith) W0
    change _ ≤ (2*Q)*(ρ^2/ε)*(H.card:ℝ)
    dsimp [W] at M ⊢
    nlinarith only [M]

end CondGeoVerif.Supplement
end ReplayedModule37

-- CGFollowupRobustRepCombine
section ReplayedModule38
open DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_cov_under_perturbation {ι : Type*} {d : ℕ}
    (x z : ι → Vec d) (H : Finset ι) (Hp : H.Nonempty) (m : Vec d) (B C : ℝ)
    (B0 : 0 ≤ B) (C0 : 0 ≤ C)
    (Ref : ∀ u : Vec d, ‖u‖=1 →
      (H.card:ℝ)⁻¹*∑ i ∈ H,(inner ℝ u (z i-m))^2 ≤ B)
    (Err : ∀ u : Vec d, ‖u‖=1 →
      (H.card:ℝ)⁻¹*∑ i ∈ H,(inner ℝ u (x i-z i))^2 ≤ C) :
    HighDimProb.QuadraticForms.opNorm (covOn x H) ≤ 2*(B+C) := by
  unfold covOn
  apply cg_robust_moment_op_le x H (meanOn x H) (2*(B+C)) (by positivity)
  intro u un
  have K : (∑ i ∈ H,(inner ℝ u (x i-m))^2) ≤
      ∑ i ∈ H,(2*(inner ℝ u (z i-m))^2+2*(inner ℝ u (x i-z i))^2) := by
    apply Finset.sum_le_sum
    intro i _
    have E : inner ℝ u (x i-m) = inner ℝ u (z i-m)+inner ℝ u (x i-z i) := by
      simp only [inner_sub_right]
      ring
    rw [E]
    nlinarith [sq_nonneg (inner ℝ u (z i-m)-inner ℝ u (x i-z i))]
  have J := (cg_robust_finset_variance_center x H Hp m u).trans K
  have r := mul_le_mul_of_nonneg_left J (by positivity : 0 ≤ (H.card:ℝ)⁻¹)
  have E : (∑ i ∈ H,(2*(inner ℝ u (z i-m))^2+2*(inner ℝ u (x i-z i))^2)) =
      2*(∑ i ∈ H,(inner ℝ u (z i-m))^2)+2*(∑ i ∈ H,(inner ℝ u (x i-z i))^2) := by
    simp only [Finset.sum_add_distrib,Finset.mul_sum]
  rw [E] at r
  exact r.trans (by nlinarith only [Ref u un,Err u un])

end CondGeoVerif.Supplement
end ReplayedModule38

-- CGFollowupRobustOverlapAggregate
section ReplayedModule39
open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

/-- Average displacement uses the total loss, whereas total squared
displacement only needs the largest individual loss. -/
theorem cg_robust_overlap_aggregate {I : Type*} (H : Finset I)
    (b v e : I → ℝ) (c E : ℝ) (cp : 0 < c)
    (v0 : ∀ i ∈ H, 0 ≤ v i) (e0 : ∀ i ∈ H, 0 ≤ e i) (eE : ∀ i ∈ H, e i ≤ E)
    (bound : ∀ i ∈ H, (b i)^2 ≤ (e i/(c^2))*v i) :
    |∑ i ∈ H,b i| ≤ Real.sqrt (∑ i ∈ H,e i)*Real.sqrt (∑ i ∈ H,v i)/c ∧
    (∑ i ∈ H,(b i)^2) ≤ (E/c^2)*(∑ i ∈ H,v i) := by
  constructor
  · have point i (hi : i ∈ H) : |b i| ≤ Real.sqrt (e i)*Real.sqrt (v i)/c := by
      have P := Real.sqrt_le_sqrt (bound i hi)
      rw [show e i / c^2 * v i = (e i*v i)/c^2 by ring,
        Real.sqrt_div (mul_nonneg (e0 i hi) (v0 i hi)),Real.sqrt_mul (e0 i hi),
        Real.sqrt_sq cp.le,Real.sqrt_sq_eq_abs] at P
      exact P
    calc
      _ ≤ ∑ i ∈ H,|b i| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ H, Real.sqrt (e i)*Real.sqrt (v i)/c := Finset.sum_le_sum point
      _ = _ / c := Finset.sum_div .. |>.symm
      _ ≤ _ := div_le_div_of_nonneg_right ?_ cp.le
    have HH := Real.sum_mul_le_sqrt_mul_sqrt H (fun i => Real.sqrt (e i)) (fun i => Real.sqrt (v i))
    have L : (∑ i ∈ H,(Real.sqrt (e i))^2) = ∑ i ∈ H,e i :=
      Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (e0 i hi))
    have R : (∑ i ∈ H,(Real.sqrt (v i))^2) = ∑ i ∈ H,v i :=
      Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (v0 i hi))
    simpa only [L,R] using HH
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => (bound i hi).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (eE i hi) (sq_nonneg _)) (v0 i hi)))

end CondGeoVerif.Supplement
end ReplayedModule39

-- CGFollowupRobustPerturbMean
section ReplayedModule40
open DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1600000 in
/-- The mean displacement uses the total retained inner-weight loss,
rather than the much larger worst individual loss. -/
theorem cg_robust_perturb_mean_of_mass_bound {N n d : ℕ} (Np : 0 < N) (np : 0 < n) (dp : 0 < d)
    (x z : Fin N → Fin n → Vec d) (ε α a CQ K0 K1 Δ cH L A : ℝ)
    (I : Finset (Fin N × Fin n)) (μ : Vec d) (B H : Finset (Fin N))
    (Ipos : I.Nonempty) (ap : 0 < a) (εp : 0 < ε) (K00 : 0 ≤ K0)
    (CQ0 : 0 ≤ CQ) (cHp : 0 < cH) (Hbig : cH*(N:ℝ) ≤ H.card) (L0 : 0 ≤ L)
    (A0 : 0 ≤ A) (αA : α ≤ A*a)
    (orig : ((Finset.univ.filter fun k : Fin N × Fin n => k.1 ∉ B ∧ x k.1 k.2 ≠ z k.1 k.2).card : ℝ) ≤
      α * N * n)
    (Ilarge : (1-a)*((N:ℝ)*n) ≤ I.card)
    (S : IsStable (fun k : Fin N × Fin n => z k.1 k.2) I a Δ μ 1)
    (θp : 0 < K1*a/ε) (θδ : (K1+K0)*a/ε ≤ 1/2)
    (tr : Stage1Traj N n) (K : ℕ) (run : IsStage1Run x ε a (kappaP a Δ) CQ K1 tr K)
    (hH : H ⊆ regular K0 a ε z x B I μ ∩ active (tr.u (K*epochLen d)))
    (mass : (∑ i ∈ H,loss (tr.w (K*epochLen d)) i) ≤ (N:ℝ)*L*a) :
    let w := tr.w (K*epochLen d)
    ‖(H.card : ℝ)⁻¹ • ∑ i ∈ H,(userMean x w i-ztrBatch z I μ i)‖ ≤
      (Real.sqrt (L+A+1)*Real.sqrt (8*cgPerturbScale (kappaP a Δ) CQ)/cH)*Real.sqrt a := by
  intro w
  classical
  have Nr : 0 < (N:ℝ) := by exact_mod_cast Np
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have Hp : 0 < (H.card:ℝ) := (mul_pos cHp Nr).trans_le Hbig
  have νp : 0 < 1-nu := by norm_num [nu]
  let θ := K1*a/ε
  let δ := K0*a/ε
  have δ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have T : θ+δ = (K1+K0)*a/ε := by dsimp [θ,δ]; ring
  have θh : θ ≤ 1/2 := by linarith
  have θ₁ : θ < 1 := by linarith
  have θ₂ : θ ≤ 2 := by linarith
  have Act : H ⊆ active (tr.u (K*epochLen d)) := fun i hi => (Finset.mem_inter.mp (hH hi)).2
  obtain ⟨_,W,Q⟩ := cg_robust_stage_weight_invariants np dp x ε a (kappaP a Δ) CQ K1 tr K run.1 θp θ₂ _ le_rfl
  have reg (i : Fin N) (hi : i ∈ H) : i ∈ regular K0 a ε z x B I μ :=
    (Finset.mem_inter.mp (hH hi)).1
  have clean (i : Fin N) (hi : i ∈ H) : i ∉ B :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (reg i hi)).1).2
  let ee (i : Fin N) := loss w i + ((Dset z x I μ i).card : ℝ)/n
  have loss0 i : 0 ≤ loss w i := by
    unfold loss userSum
    apply sub_nonneg.mpr
    exact (Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => (W i j).2)).trans_eq (by simp [nr.ne'])
  have ee0 i : 0 ≤ ee i := add_nonneg (loss0 i) (by positivity)
  have eeH (i : Fin N) (hi : i ∈ H) : ee i ≤ θ+δ := by
    have X := (Q i (Finset.mem_filter.mp (Act hi)).2).le
    have Y : ((Dset z x I μ i).card : ℝ)/n ≤ δ := by
      exact (div_le_iff₀ nr).mpr (Finset.mem_filter.mp (reg i hi)).2
    exact add_le_add X Y
  have eeS : (∑ i ∈ H,ee i) ≤ (N:ℝ)*(L+A+1)*a := by
    have Z := cg_robust_good_mismatch_count z x B H I μ α a clean orig Ilarge
    have Z' : (∑ i ∈ H,((Dset z x I μ i).card : ℝ)/n) ≤ (α+a)*N := by
      rw [← Finset.sum_div,div_le_iff₀ nr]
      exact Z
    have J := mul_le_mul_of_nonneg_right (add_le_add_right αA a) Nr.le
    unfold ee
    rw [Finset.sum_add_distrib]
    nlinarith only [mass,Z',J]
  have C0 : 0 ≤ (Real.sqrt (L+A+1)*Real.sqrt (8*cgPerturbScale (kappaP a Δ) CQ)/cH)*Real.sqrt a := by positivity
  apply cg_robust_norm_le_unit_test _ _ C0
  intro u un
  let b (i : Fin N) := inner ℝ u (userMean x w i-ztrBatch z I μ i)
  let V (i : Fin N) :=
    (∑ j, 2*w i j*(inner ℝ u (x i j-userMean x w i))^2) +
              ∑ j,(1/(n:ℝ))*(inner ℝ u (ztr z I μ i j-ztrBatch z I μ i))^2
  have V0 i : 0 ≤ V i := by
    unfold V
    apply add_nonneg
    · exact Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (by norm_num) (W i j).1) (sq_nonneg _))
    · exact Finset.sum_nonneg (fun j _ => by positivity)
  have sq (i : Fin N) (hi : i ∈ H) : (b i)^2 ≤ (ee i/1^2)*(8*V i) := by
    have U := Q i (Finset.mem_filter.mp (Act hi)).2
    have D : ((Dset z x I μ i).card : ℝ) ≤ (((Dset z x I μ i).card : ℝ)/n)*n :=
      (div_mul_cancel₀ _ nr.ne').symm.le
    have H := cg_robust_row_perturb_sq np x z w i I μ u (loss w i)
      (((Dset z x I μ i).card : ℝ)/n) (W i) le_rfl D (by linarith) ((eeH i hi).trans (T.trans_le θδ)) (ee0 i)
    convert H using 1 <;> simp only [one_pow,div_one,ee,b,V] <;> ring
  have X := cg_robust_active_centered_variance Np np dp x ε a (kappaP a Δ) CQ K1 tr K run θp θ₁ H Act u un
  have Y := cg_robust_clean_within_rows Np np z I μ u a Δ ap.le Ipos S H
  rw [un,one_pow,mul_one] at Y
  have VS : (∑ i ∈ H,8*V i) ≤ (N:ℝ)*(8*cgPerturbScale (kappaP a Δ) CQ) := by
    rw [← Finset.mul_sum]
    dsimp [V]
    rw [Finset.sum_add_distrib]
    have X' : (∑ i ∈ H,∑ j,2*w i j*(inner ℝ u (x i j-userMean x w i))^2) ≤
        2*((N:ℝ)*(16*CQ*kappaP a Δ/(1-nu))) := by
      have PP := mul_le_mul_of_nonneg_left X (by norm_num : (0:ℝ)≤2)
      simp_rw [Finset.mul_sum] at PP
      simpa only [mul_assoc] using PP
    exact (mul_le_mul_of_nonneg_left (add_le_add X' Y) (by norm_num : (0:ℝ)≤8)).trans_eq (by
      unfold cgPerturbScale kappaP; ring)
  have agg := (cg_robust_overlap_aggregate H b (fun i => 8*V i) ee 1 (θ+δ)
    (by norm_num) (fun i _ => mul_nonneg (by norm_num) (V0 i)) (fun i _ => ee0 i) eeH sq).1
  rw [div_one] at agg
  have Bnd := agg.trans (mul_le_mul (Real.sqrt_le_sqrt eeS) (Real.sqrt_le_sqrt VS)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have eq : Real.sqrt ((N:ℝ)*(L+A+1)*a)*Real.sqrt ((N:ℝ)*(8*cgPerturbScale (kappaP a Δ) CQ)) =
      (N:ℝ)*Real.sqrt (L+A+1)*Real.sqrt (8*cgPerturbScale (kappaP a Δ) CQ)*Real.sqrt a := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ (N:ℝ)*(L+A+1)),
        Real.sqrt_mul Nr.le,Real.sqrt_mul Nr.le]
    calc
      _ = (Real.sqrt (N:ℝ))^2*Real.sqrt (L+A+1)*Real.sqrt (8*cgPerturbScale (kappaP a Δ) CQ)*Real.sqrt a := by ring
      _ = _ := by rw [Real.sq_sqrt Nr.le]
  rw [eq] at Bnd
  have NH : (H.card:ℝ)⁻¹*(N:ℝ) ≤ cH⁻¹ := by
    rw [inv_mul_eq_div,div_le_iff₀ Hp]
    rw [← div_eq_inv_mul,le_div_iff₀ cHp,mul_comm (N:ℝ)]
    exact Hbig
  simp only [real_inner_smul_right,inner_sum]
  change (H.card:ℝ)⁻¹*(∑ i ∈ H,b i) ≤ _
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans Bnd) (by positivity)).trans
  calc
    _ = ((H.card:ℝ)⁻¹*(N:ℝ))* (Real.sqrt (L+A+1)*Real.sqrt (8*cgPerturbScale (kappaP a Δ) CQ)*Real.sqrt a) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right NH (by positivity)).trans_eq (by ring)

end CondGeoVerif.Supplement
end ReplayedModule40

-- CGFollowupRobustRepExact
section ReplayedModule41
open DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 3200000 in
theorem cg_robust_representatives_exact :
    ∀ Cref CΔ Cρ CS : ℝ, 0 < Cref → 0 < CΔ → 0 < Cρ → 0 < CS →
    ∃ K0min : ℝ, 0 < K0min ∧ ∀ K0 : ℝ, K0min ≤ K0 →
    ∃ K1min : ℝ, ∀ K1 : ℝ, K1min ≤ K1 → 2 * K0 ≤ K1 →
    ∃ CQmin : ℝ, ∀ CQ : ℝ, CQmin ≤ CQ →
    ∃ CH : ℝ, 0 < CH ∧ ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (N n d : ℕ), 1 ≤ N → 1 ≤ n → 1 ≤ d →
    ∀ (ε α δ : ℝ) (z x : Fin N → Fin n → Vec d) (B : Finset (Fin N))
      (I : Finset (Fin N × Fin n)) (μ : Vec d),
      IsContext Cref CΔ ε α δ z x B I μ → ε < c →
      let α' := alphaP Cref N n d α δ
      let Δ := deltaP CΔ α'
      let κ := kappaP α' Δ
      let ρ := rhoP Cρ κ N n d δ
      let lam := lambdaP ρ ε
      10 * K1 * α' < ε →
      ∀ J : Finset (Fin N), (1 - ε / 4) * (N : ℝ) ≤ J.card →
        IsStable (ztrBatch z I μ) J (ε / 4) (CS * ρ) (ztrMean z I μ) (lam • 1) →
      ∀ (tr : Stage1Traj N n) (K : ℕ), IsStage1Run x ε α' κ CQ K1 tr K →
        ∃ H : Finset (Fin N),
          H ⊆ regular K0 α' ε z x B I μ ∩ active (tr.u (K * epochLen d)) ∧
          (1 - CH * ε) * (N : ℝ) ≤ H.card ∧
          ‖meanOn (userMean x (tr.w (K * epochLen d))) H - μ‖ ≤
            C * (Δ + ρ + Real.sqrt (α' * κ)) ∧
          HighDimProb.QuadraticForms.opNorm (covOn (userMean x (tr.w (K * epochLen d))) H) ≤
            C * (lam + α' * κ / ε) := by
  classical
  intro Cref CΔ Cρ CS Cr Cd Cρp CSp
  let A := 1/Cref
  have A0 : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨1,by norm_num,?_⟩
  intro K0 K01
  refine ⟨1,?_⟩
  intro K1 K11 KK
  refine ⟨64,?_⟩
  intro CQ CQ64
  let L := cgLedgerBad A K1
  let Sc := cgLedgerScale A K1
  let CH := (A+2)+3*L+(A+2)+1
  let Kc := 1+CΔ^2
  let Vc := cgPerturbScale Kc CQ
  let Q : ℝ := 1+4*CS^2
  let C₁ := Real.sqrt (2*L+A+1)*Real.sqrt (8*Vc)/(1/2)
  let C₂ := 2*(CS+Real.sqrt (Q*CH))
  let C₃ := (16*(K1+K0))*Vc
  let C := 1+C₁+C₂+2*(C₃+2*Q)
  let c := 1/(256*(Sc+CH+1))
  have K0p : 0 < K0 := by linarith
  have K1p : 0 < K1 := by linarith
  have CQp : 0 < CQ := by linarith
  have νp : 0 < 1-nu := by norm_num [nu]
  have L0 : 0 ≤ L := by dsimp [L,cgLedgerBad]; positivity
  have Scp : 0 < Sc := by dsimp [Sc,cgLedgerScale]; positivity
  have CHp : 0 < CH := by dsimp [CH]; positivity
  have Kcp : 0 < Kc := by dsimp [Kc]; positivity
  have Vcp : 0 < Vc := by dsimp [Vc,cgPerturbScale]; positivity
  have Qp : 0 < Q := by dsimp [Q]; positivity
  have C₁0 : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have C₂0 : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have C₃0 : 0 ≤ C₃ := by dsimp [C₃]; positivity
  refine ⟨CH,CHp,C,by dsimp [C]; positivity,c,by dsimp [c]; positivity,?_⟩
  intro N n d Np np dp ε α δ z x B I μ ctx εc a Δ κ ρ lam Ha J Jlarge JS tr K run
  obtain ⟨εp,α0,δp,δu,Bbig,orig,Ilarge,stable⟩ := ctx
  have Nr : 0 < (N:ℝ) := by exact_mod_cast Np
  have nr : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have Small₀ : (Sc+CH+1)*ε ≤ 1/256 := by
    change ε < 1/(256*(Sc+CH+1)) at εc
    have B := (lt_div_iff₀ (by positivity : 0 < 256*(Sc+CH+1))).mp εc
    nlinarith only [B]
  have Small : Sc*ε ≤ 1/256 := by
    nlinarith only [Small₀,mul_nonneg (show 0 ≤ CH+1 by positivity) εp.le]
  have CHε : CH*ε ≤ 1/256 := by
    nlinarith only [Small₀,mul_nonneg (show 0 ≤ Sc+1 by positivity) εp.le]
  obtain ⟨ap,αb⟩ := cg_robust_alphaP_bounds Cref α δ N n d Cr Np np dp α0 δp δu
  change 0 < a at ap
  have αA : α ≤ A*a := by
    change α ≤ 1/Cref*a
    have E : 1/Cref*a = a/Cref := by ring
    rw [E,le_div_iff₀ Cr,mul_comm]
    exact αb
  have εu : ε < 1 := by
    have T : 0 ≤ (Sc+CH)*ε := by positivity
    nlinarith only [Small₀,T]
  obtain ⟨aH,θp,θδ⟩ := cg_robust_perturb_small_parameters K0 K1 a ε ap εp εu K01 KK Ha
  have θ₂ : K1*a/ε ≤ 2 := by
    have V : 0 ≤ K0*a/ε := by positivity
    have T : (K1+K0)*a/ε=K1*a/ε+K0*a/ε := by ring
    linarith only [V,T,θδ]
  have Ipos := cg_robust_reference_large_nonempty I Np np a (by linarith) Ilarge
  obtain ⟨f,F0,Fmatch,FHi,FLo,Fcomp⟩ := cg_robust_book_prefix Np np dp z x B I μ
    A K0 K1 α a ε Δ CQ A0 K01 KK αA ap εp Ha Small Bbig CQ64 orig Ilarge Ipos stable tr K run.1 _ le_rfl
  obtain ⟨U,W,_⟩ := cg_robust_stage_weight_invariants np dp x ε a κ CQ K1 tr K run.1 θp θ₂ _ le_rfl
  let w := tr.w (K*epochLen d)
  let u := tr.u (K*epochLen d)
  let R := regular K0 a ε z x B I μ
  let Jc := (Finset.univ : Finset (Fin N)) \ R
  let H := R ∩ active u ∩ J
  have Hsub : H ⊆ R ∩ active u := Finset.inter_subset_left
  have HJ : H ⊆ J := Finset.inter_subset_right
  have Hact : H ⊆ active u := fun i hi => (Finset.mem_inter.mp (Hsub hi)).2
  obtain ⟨δp,_,_,_,_,αδ,_,_⟩ := cg_robust_ledger_small_coefficients A K0 K1 α a ε A0 K01 KK αA ap εp Ha
  have Rloss : (Jc.card:ℝ) ≤ (A+2)*ε*N := by
    have X := cg_robust_irregular_card np z x B I μ α a ε K0 δp Bbig orig Ilarge
    change (Jc.card:ℝ) ≤ _ at X
    have Y := mul_le_mul_of_nonneg_right αδ Nr.le
    have E : (α+a)*(N:ℝ)/(K0*a/ε) = ((α+a)/(K0*a/ε))*N := by ring
    rw [E] at X
    nlinarith only [X,Y]
  have Pmass := cg_robust_book_mass_full Np np z x B I μ A K0 K1 α a ε A0 K01 KK αA ap εp Ha Small
    Bbig orig Ilarge u w f U W F0 Fmatch FHi FLo Fcomp
  have Aloss := cg_robust_active_card_of_mass Np np u w (((A+2)+3*L)*ε) U (fun i j => (W i j).2) Pmass
  have JJloss : (((Finset.univ : Finset (Fin N)) \ J).card:ℝ) ≤ ε*N/4 := by
    have E : (((Finset.univ : Finset (Fin N)) \ J).card:ℝ) + J.card = N := by
      have X := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
      rw [Finset.card_univ,Fintype.card_fin] at X
      exact_mod_cast X
    nlinarith only [E,Jlarge]
  have Hloss : (N:ℝ)-(H.card:ℝ) ≤ CH*ε*N := by
    have B := cg_robust_rep_complement R (active u) J
    simp only [Fintype.card_fin] at B
    change (N:ℝ)-(H.card:ℝ) ≤ (Jc.card:ℝ)+_+_ at B
    dsimp [CH]
    nlinarith only [B,Rloss,Aloss,JJloss,mul_pos εp Nr]
  have Hlarge : (1-CH*ε)*(N:ℝ) ≤ H.card := by nlinarith only [Hloss]
  have Half : (N:ℝ)/2 ≤ H.card := by
    have R := mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 1-CH*ε by linarith) Nr.le
    exact (by simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul] using R.trans Hlarge)
  have Hpos : 0 < (H.card:ℝ) := (by positivity : 0 < (N:ℝ)/2).trans_le Half
  have Hp : H.Nonempty := Finset.card_pos.mp (by exact_mod_cast Hpos)
  letI : Nonempty (Fin N) := ⟨⟨0,Np⟩⟩
  refine ⟨H,Hsub,Hlarge,?_,?_⟩
  all_goals
    have κeq : κ = Kc := cg_robust_kappa_fixed CΔ a ap
    have κ1 : 1 ≤ κ := by rw [κeq]; exact le_add_of_nonneg_right (sq_nonneg _)
    have ρ0 : 0 ≤ ρ := by dsimp [ρ,rhoP]; positivity
    have Δ0 : 0 ≤ Δ := by dsimp [Δ,deltaP]; positivity
    have lam0 : 0 ≤ lam := by dsimp [lam,lambdaP]; positivity
    have Ref := cg_robust_kept_reference (ztrBatch z I μ) (ztrMean z I μ) H J HJ
      ε ρ CS CH εp ρ0 CSp.le CHp.le (by simpa only [Fintype.card_fin] using Half)
      (by simpa only [Fintype.card_fin] using Hloss) JS
  · have X := (cg_robust_book_state Np np z x B I μ A K0 K1 α a ε A0 K01 KK αA ap εp Ha Small
      Bbig orig Ilarge u w f U W F0 Fmatch FHi FLo Fcomp).1
    have loss0 i : 0 ≤ loss w i := by
      rw [← cg_robust_row_debt np w i]
      exact Finset.sum_nonneg (fun j _ => sub_nonneg.mpr (W i j).2)
    have lossSum : (∑ i ∈ H,loss w i) ≤ (N:ℝ)*(2*L)*a :=
      (Finset.sum_le_sum_of_subset_of_nonneg Hact (fun i _ _ => loss0 i)).trans X
    have Y := cg_robust_perturb_mean_of_mass_bound Np np dp x z ε α a CQ K0 K1 Δ
      (1/2) (2*L) A I μ B H Ipos ap εp K0p.le CQp.le (by norm_num)
      (by simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul] using Half)
      (by positivity) A0 αA orig Ilarge stable θp θδ tr K run Hsub lossSum
    have Yb : ‖meanOn (userMean x w) H-meanOn (ztrBatch z I μ) H‖ ≤ C₁*Real.sqrt a := by
      rw [cg_robust_meanOn_sub_seq]
      change _ ≤ (Real.sqrt (2*L+A+1)*Real.sqrt (8*cgPerturbScale κ CQ)/(1/2))*Real.sqrt a at Y
      rw [κeq] at Y
      exact Y
    have M := cg_robust_trunc_mean_stable Np np z I μ a Δ ap.le Ipos stable
    have Mu : ‖meanOn (userMean x w) H-μ‖ ≤ C₁*Real.sqrt a+C₂*ρ+Δ := by
      have R : ‖meanOn (userMean x w) H-μ‖ ≤
          ‖meanOn (userMean x w) H-meanOn (ztrBatch z I μ) H‖+
          ‖meanOn (ztrBatch z I μ) H-μ‖ := by
        simpa only [dist_eq_norm] using dist_triangle (meanOn (userMean x w) H)
          (meanOn (ztrBatch z I μ) H) μ
      have V : ‖meanOn (ztrBatch z I μ) H-μ‖ ≤
          ‖meanOn (ztrBatch z I μ) H-ztrMean z I μ‖+‖ztrMean z I μ-μ‖ := by
        simpa only [dist_eq_norm] using dist_triangle (meanOn (ztrBatch z I μ) H)
          (ztrMean z I μ) μ
      exact R.trans ((add_le_add Yb (V.trans (add_le_add Ref.1 M))).trans_eq (by ring))
    apply Mu.trans
    have K : Real.sqrt a ≤ Real.sqrt (a*κ) :=
      Real.sqrt_le_sqrt (by nlinarith [mul_nonneg ap.le (sub_nonneg.mpr κ1)])
    have L₁ := mul_le_mul_of_nonneg_left K C₁0
    have L₂ := mul_le_mul_of_nonneg_right (show C₁≤C by dsimp [C]; linarith) (Real.sqrt_nonneg (a*κ))
    have L₃ := mul_le_mul_of_nonneg_right (show C₂≤C by dsimp [C]; linarith) ρ0
    have L₄ := mul_le_mul_of_nonneg_right (show 1≤C by dsimp [C]; linarith) Δ0
    nlinarith only [L₁,L₂,L₃,L₄]
  · have E (v : Vec d) (vn : ‖v‖=1) :
      (H.card:ℝ)⁻¹*∑ i ∈ H,(inner ℝ v (userMean x w i-ztrBatch z I μ i))^2 ≤ C₃*a/ε := by
      have Y := cg_robust_perturb_sq_stage Np np dp x z ε a CQ K0 K1 Δ I μ B H
        Ipos ap εp K0p.le CQp.le stable θp θδ tr K run Hsub v vn
      change _ ≤ (N:ℝ)*(8*((K1+K0)*a/ε))*cgPerturbScale κ CQ at Y
      rw [κeq] at Y
      rw [inv_mul_eq_div,div_le_iff₀ Hpos]
      have K := mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ 2*H.card by linarith)
        (show 0 ≤ (8*((K1+K0)*a/ε))*Vc by positivity)
      apply Y.trans
      change (N:ℝ)*(8*((K1+K0)*a/ε))*Vc ≤ C₃*a/ε*(H.card:ℝ)
      calc
        _ = (N:ℝ)*(8*((K1+K0)*a/ε)*Vc) := by ring
        _ ≤ _ := K
        _ = _ := by dsimp [C₃]; ring
    have Cov := cg_robust_cov_under_perturbation (userMean x w) (ztrBatch z I μ) H Hp (ztrMean z I μ)
      (2*Q*lam) (C₃*a/ε) (by positivity) (by positivity) Ref.2 E
    apply Cov.trans
    have K : a/ε ≤ a*κ/ε := div_le_div_of_nonneg_right
      (by nlinarith [mul_nonneg ap.le (sub_nonneg.mpr κ1)]) εp.le
    have J := mul_le_mul_of_nonneg_left K C₃0
    have E₁ := mul_le_mul_of_nonneg_right (show 2*C₃ ≤ C by dsimp [C]; linarith)
      (show 0 ≤ a*κ/ε by positivity)
    have E₂ := mul_le_mul_of_nonneg_right (show 2*(2*Q) ≤ C by dsimp [C]; linarith) lam0
    calc
      _ = 2*(2*Q)*lam+2*(C₃*(a/ε)) := by ring
      _ ≤ C*lam+2*(C₃*(a*κ/ε)) :=
        add_le_add E₂ (mul_le_mul_of_nonneg_left J (by norm_num))
      _ ≤ C*lam+C*(a*κ/ε) := add_le_add (le_refl _) (by simpa only [mul_assoc] using E₁)
      _ = _ := by ring

end CondGeoVerif.Supplement
end ReplayedModule41

open DoubleCorrRME MeasureTheory Set
open scoped ENNReal

open Classical in
theorem solution :
    ∀ Cref CΔ Cρ CS : ℝ, 0 < Cref → 0 < CΔ → 0 < Cρ → 0 < CS →
    ∃ K0min : ℝ, 0 < K0min ∧ ∀ K0 : ℝ, K0min ≤ K0 →
    ∃ K1min : ℝ, ∀ K1 : ℝ, K1min ≤ K1 → 2 * K0 ≤ K1 →
    ∃ CQmin : ℝ, ∀ CQ : ℝ, CQmin ≤ CQ →
    ∃ CH : ℝ, 0 < CH ∧ ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (N n d : ℕ), 1 ≤ N → 1 ≤ n → 1 ≤ d →
    ∀ (ε α δ : ℝ) (z x : Fin N → Fin n → Vec d) (B : Finset (Fin N))
      (I : Finset (Fin N × Fin n)) (μ : Vec d),
      IsContext Cref CΔ ε α δ z x B I μ → ε < c →
      let α' := alphaP Cref N n d α δ
      let Δ := deltaP CΔ α'
      let κ := kappaP α' Δ
      let ρ := rhoP Cρ κ N n d δ
      let lam := lambdaP ρ ε
      10 * K1 * α' < ε →
      ∀ J : Finset (Fin N), (1 - ε / 4) * (N : ℝ) ≤ J.card →
        IsStable (ztrBatch z I μ) J (ε / 4) (CS * ρ) (ztrMean z I μ) (lam • 1) →
      ∀ (tr : Stage1Traj N n) (K : ℕ), IsStage1Run x ε α' κ CQ K1 tr K →
        ∃ H : Finset (Fin N),
          H ⊆ regular K0 α' ε z x B I μ ∩ active (tr.u (K * epochLen d)) ∧
          (1 - CH * ε) * (N : ℝ) ≤ H.card ∧
          ‖meanOn (userMean x (tr.w (K * epochLen d))) H - μ‖ ≤
            C * (Δ + ρ + Real.sqrt (α' * κ)) ∧
          HighDimProb.QuadraticForms.opNorm (covOn (userMean x (tr.w (K * epochLen d))) H) ≤
            C * (lam + α' * κ / ε) := by
  exact CondGeoVerif.Supplement.cg_robust_representatives_exact

#print axioms solution
