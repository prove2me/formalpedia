-- Prove2me | solution 1 for LookaheadAPI.LeastSquares.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:29:17.819956+00:00
-- url     : https://prove2.me/submissions/c2665917-5035-4ea9-835a-1d2621c74f45

import Mathlib
import Definitions.hex_8c.hex_8b.Def_LookaheadAPI_LeastSquares_MDP
import Definitions.hex_e2.hex_fa.Def_LookaheadAPI_LeastSquares_LSOperator
import Definitions.hex_3a.hex_76.Def_LookaheadAPI_LeastSquares_Algorithms
import Definitions.hex_b0.hex_81.Def_LookaheadAPI_LeastSquares_Supplement_Algorithm4
import Definitions.hex_1d.hex_5f.Def_LookaheadAPI_LeastSquares_Supplement_GDConstants

open LookaheadAPI
open LookaheadAPI.LeastSquares
open LookaheadAPI.LeastSquares.Supplement

/-- Theorem 2 (arXiv:2109.13419v7, p. 17, (13)), corrected: if `m + H − 1 > log(2δ_FV)/log(1/α)`,
then under Assumptions 1–2 and the added premise `α_{GD,γ} < 1` (asserted on p. 24 of the
paper's proof; without it the printed theorem is false), every run of Algorithm 4 satisfies, for
every `k` (and `μ_0` any deterministic policy),
`‖J^{μ_k} − J^*‖_∞ ≤ α^{kH}/(1−α) + (2α^H ‖J^{μ_0} − J_0‖_∞/(1−α)) k max(α^H, β)^{k−1}
  + (2α^H τ/(1−β) + ε_LA)/((1−α^H)(1−α))`, with the gradient-descent `β` and `τ` of (12). -/
theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
    [DecidableEq A] [Nonempty A] (M : MDP S A) {d : ℕ} (Φ : Matrix S (Fin d) ℝ)
    (D : ℕ → Finset S) (m H : ℕ) (hH : 1 ≤ H) (εLA εPE γ : ℝ) (η : ℕ)
    (hmH : ((m + H - 1 : ℕ) : ℝ) > Real.log (2 * deltaFV Φ D) / Real.log (1 / M.α))
    (J : ℕ → S → ℝ) (μ : ℕ → S → A) (w : ℕ → S → ℝ) (θ : ℕ → Fin d → ℝ)
    (hA1 : Assumption1 Φ D w εPE)
    (hA2 : Assumption2 M Φ D m H γ η)
    (hGD : alphaGD Φ D γ < 1)
    (hrun : IsRunAlg4 M Φ D m H εLA γ η J μ w θ) (k : ℕ) :
    ‖valueOf M (μ k) - optValue M‖ ≤
      M.α ^ (k * H) / (1 - M.α) +
      2 * M.α ^ H * ‖valueOf M (μ 0) - J 0‖ / (1 - M.α) * k *
        max (M.α ^ H) (betaGD M Φ D m H γ η) ^ (k - 1) +
      (2 * M.α ^ H * (tauGD M Φ D m H εPE γ η / (1 - betaGD M Φ D m H γ η)) + εLA) /
        ((1 - M.α ^ H) * (1 - M.α)) := by
          have hα0 : 0 < M.α := M.α_pos
          have hα1 : M.α < 1 := M.α_lt_one
          have hopnL : ∀ D' : Finset S, 0 ≤ opNormInf (lsOp Φ D') := by
            intro D'
            unfold opNormInf
            exact @norm_nonneg _ Matrix.linftyOpSeminormedAddCommGroup.toSeminormedAddGroup _
          have hopnΦ : 0 ≤ opNormInf Φ := by
            unfold opNormInf
            exact @norm_nonneg _ Matrix.linftyOpSeminormedAddCommGroup.toSeminormedAddGroup _
          have hFV0 : 0 ≤ deltaFV Φ D := Real.iSup_nonneg (fun k => hopnL _)
          have hApp0 : 0 ≤ deltaApp M Φ D := Real.iSup_nonneg (fun k => Real.iSup_nonneg (fun _ => norm_nonneg _))
          have hGD0 : 0 ≤ alphaGD Φ D γ := Real.iSup_nonneg (fun k => Real.iSup_nonneg (fun _ => abs_nonneg _))
          have hsig0 : 0 ≤ sigmaMin Φ := Real.iInf_nonneg (fun _ => Real.sqrt_nonneg _)
          have hgdF0 : 0 ≤ gdFactor Φ := by
            unfold gdFactor; exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hopnΦ)) hsig0
          have hbLS0 : 0 ≤ betaLS M Φ D m H := by unfold betaLS; positivity
          have htLS0 : 0 ≤ tauLS M Φ D m H εPE := by
            unfold tauLS
            have : 0 < 1 - M.α := by linarith
            have := hA1.2.1
            positivity
          have hτ0 : 0 ≤ tauGD M Φ D m H εPE γ η := by
            unfold tauGD
            have : 0 < 1 - M.α := by linarith
            have : 0 ≤ Real.sqrt (Fintype.card S) * opNormInf Φ / ((1 - M.α) * sigmaMin Φ) * alphaGD Φ D γ ^ η := by
              have := hopnΦ
              positivity
            have : 0 ≤ (1 + gdFactor Φ * alphaGD Φ D γ ^ η) * tauLS M Φ D m H εPE := by positivity
            linarith
          have hβ0 : 0 ≤ betaGD M Φ D m H γ η := by unfold betaGD; positivity
          have hbLS : betaLS M Φ D m H < 1 / 2 := by
            unfold betaLS
            rcases hFV0.eq_or_lt with h | h
            · rw [← h]; norm_num
            · have hl : 0 < Real.log (1 / M.α) := Real.log_pos (one_lt_one_div hα0 hα1)
              have h1 := (div_lt_iff₀ hl).1 hmH
              rw [← Real.log_rpow (by positivity), Real.rpow_natCast] at h1
              have h2 := (Real.log_lt_log_iff (by positivity) (by positivity)).1 h1
              rw [one_div_pow, lt_one_div (by positivity) (by positivity)] at h2
              have h3 := (lt_div_iff₀ (by positivity : (0:ℝ) < 2 * deltaFV Φ D)).1 h2
              linarith
          have hgd : gdFactor Φ * alphaGD Φ D γ ^ η < 1 / 3 := by
            have hη := hA2.2.2
            rcases hgdF0.eq_or_lt with h | h
            · rw [← h]; norm_num
            rcases hGD0.eq_or_lt with h' | h'
            · rw [← h']
              have : η ≠ 0 := by
                intro he; rw [he, ← h'] at hη; simp at hη
              rw [zero_pow this]; norm_num
            · have hl : 0 < Real.log (1 / alphaGD Φ D γ) := Real.log_pos (one_lt_one_div h' hGD)
              have h1 := (div_lt_iff₀ hl).1 hη
              rw [← Real.log_rpow (by positivity), Real.rpow_natCast] at h1
              have h3 : 0 < 3 * Real.sqrt (Fintype.card S) * opNormInf Φ / sigmaMin Φ := by
                have : gdFactor Φ = Real.sqrt (Fintype.card S) * opNormInf Φ / sigmaMin Φ := rfl
                rw [mul_assoc, mul_div_assoc, ← this]; positivity
              have h2 := (Real.log_lt_log_iff h3 (by positivity)).1 h1
              rw [one_div_pow, lt_one_div h3 (by positivity)] at h2
              have : gdFactor Φ = Real.sqrt (Fintype.card S) * opNormInf Φ / sigmaMin Φ := rfl
              rw [this]
              have hp : 0 < alphaGD Φ D γ ^ η := by positivity
              rw [mul_assoc, mul_div_assoc] at h2
              rw [lt_div_iff₀ (by positivity)] at h2 ⊢
              linarith
          have hβ1 : betaGD M Φ D m H γ η < 1 := by
            have hp : 0 ≤ gdFactor Φ * alphaGD Φ D γ ^ η := mul_nonneg hgdF0 (pow_nonneg hGD0 η)
            have hb : betaLS M Φ D m H + 1 ≤ 3 / 2 := by linarith
            have := mul_le_mul_of_nonneg_left hb hp
            unfold betaGD
            linarith
          open Matrix in
          have hmv : ∀ (X : Matrix S S ℝ) (v : S → ℝ), ‖X *ᵥ v‖ ≤ opNormInf X * ‖v‖ := by
            intro X v; unfold opNormInf; exact Matrix.linfty_opNorm_mulVec X v
          open Matrix in
          have hmvΦ : ∀ (v : Fin d → ℝ), ‖Φ *ᵥ v‖ ≤ opNormInf Φ * ‖v‖ := by
            intro v; unfold opNormInf; exact Matrix.linfty_opNorm_mulVec Φ v
          open Matrix in
          have hFVk : ∀ k, opNormInf (lsOp Φ (D k)) ≤ deltaFV Φ D := by
            intro k
            have hb : BddAbove (Set.range fun k => opNormInf (lsOp Φ (D k))) :=
              ((Set.finite_range (fun D' : Finset S => opNormInf (lsOp Φ D'))).subset
                (Set.range_comp_subset_range D _)).bddAbove
            exact le_ciSup hb k
          open Matrix in
          have hAppk : ∀ k (μ' : S → A), ‖lsOp Φ (D k) *ᵥ valueOf M μ' - valueOf M μ'‖ ≤ deltaApp M Φ D := by
            intro k μ'
            have hb1 : ∀ D' : Finset S, BddAbove (Set.range fun μ' : S → A => ‖lsOp Φ D' *ᵥ valueOf M μ' - valueOf M μ'‖) :=
              fun D' => (Set.finite_range _).bddAbove
            have hb : BddAbove (Set.range fun k => ⨆ μ' : S → A, ‖lsOp Φ (D k) *ᵥ valueOf M μ' - valueOf M μ'‖) :=
              ((Set.finite_range (fun D' : Finset S => ⨆ μ' : S → A, ‖lsOp Φ D' *ᵥ valueOf M μ' - valueOf M μ'‖)).subset
                (Set.range_comp_subset_range D _)).bddAbove
            exact le_trans (le_ciSup (hb1 (D k)) μ') (le_ciSup hb k)
          open Matrix in
          have hcontr : ∀ k (v : Fin d → ℝ), norm2 ((1 - γ • gram Φ (D k)) *ᵥ v) ≤ alphaGD Φ D γ * norm2 v := by
            intro k v
            have hG := gram_isHermitian Φ (D k)
            have hGt : (gram Φ (D k))ᵀ = gram Φ (D k) := by
              have := hG.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
            have hBt : (1 - γ • gram Φ (D k))ᵀ = 1 - γ • gram Φ (D k) := by
              rw [Matrix.transpose_sub, Matrix.transpose_smul, hGt, Matrix.transpose_one]
            have hBb : ∀ j, (1 - γ • gram Φ (D k)) *ᵥ ⇑(hG.eigenvectorBasis j) = (1 - γ * gramEig Φ (D k) j) • ⇑(hG.eigenvectorBasis j) := by
              intro j
              rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hG.mulVec_eigenvectorBasis j, smul_smul, sub_smul, one_smul]
              rfl
            have hpars : ∀ u : Fin d → ℝ, ∑ i, u i ^ 2 = ∑ j, (u ⬝ᵥ ⇑(hG.eigenvectorBasis j)) ^ 2 := by
              intro u
              have := (hG.eigenvectorBasis).sum_inner_mul_inner (WithLp.toLp 2 u) (WithLp.toLp 2 u)
              simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
              rw [show ∑ i, u i ^ 2 = u ⬝ᵥ u by simp [dotProduct, sq]]
              rw [← this]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [sq, dotProduct_comm]
            have hμ : ∀ j, |1 - γ * gramEig Φ (D k) j| ≤ alphaGD Φ D γ := by
              intro j
              have hb1 : BddAbove (Set.range fun i => |1 - γ * gramEig Φ (D k) i|) := (Set.finite_range _).bddAbove
              have hb : BddAbove (Set.range fun k => ⨆ i : Fin d, |1 - γ * gramEig Φ (D k) i|) :=
                ((Set.finite_range (fun D' : Finset S => ⨆ i : Fin d, |1 - γ * gramEig Φ D' i|)).subset
                  (Set.range_comp_subset_range D _)).bddAbove
              exact le_trans (le_ciSup hb1 j) (le_ciSup hb k)
            have hcoef : ∀ j, ((1 - γ • gram Φ (D k)) *ᵥ v) ⬝ᵥ ⇑(hG.eigenvectorBasis j) = (1 - γ * gramEig Φ (D k) j) * (v ⬝ᵥ ⇑(hG.eigenvectorBasis j)) := by
              intro j
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBt, hBb, smul_dotProduct, smul_eq_mul, dotProduct_comm]
            have hsq : ∑ i, ((1 - γ • gram Φ (D k)) *ᵥ v) i ^ 2 ≤ alphaGD Φ D γ ^ 2 * ∑ i, v i ^ 2 := by
              rw [hpars, hpars v, Finset.mul_sum]
              refine Finset.sum_le_sum fun j _ => ?_
              rw [hcoef, mul_pow]
              exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hμ j) 2) (sq_nonneg _)
            unfold norm2
            rw [← Real.sqrt_sq hGD0, ← Real.sqrt_mul (sq_nonneg _)]
            exact Real.sqrt_le_sqrt hsq
          open Matrix in
          have hsig : ∀ x : Fin d → ℝ, sigmaMin Φ * norm2 x ≤ Real.sqrt (∑ s, (Φ *ᵥ x) s ^ 2) := by
            intro x
            have hn0 : 0 ≤ norm2 x := Real.sqrt_nonneg _
            rcases hn0.eq_or_lt with h | h
            · rw [← h, mul_zero]; exact Real.sqrt_nonneg _
            · have hxx : x ⬝ᵥ x = norm2 x ^ 2 := by
                unfold norm2; rw [Real.sq_sqrt (by positivity)]; simp [dotProduct, sq]
              have hu : ((norm2 x)⁻¹ • x) ⬝ᵥ ((norm2 x)⁻¹ • x) = 1 := by
                rw [smul_dotProduct, dotProduct_smul, hxx, smul_eq_mul, smul_eq_mul]; field_simp
              have hle := ciInf_le (f := fun x : {x : Fin d → ℝ // x ⬝ᵥ x = 1} => Real.sqrt ((Φ *ᵥ x.1) ⬝ᵥ (Φ *ᵥ x.1)))
                ⟨0, by rintro _ ⟨y, rfl⟩; exact Real.sqrt_nonneg _⟩ ⟨_, hu⟩
              have hs : sigmaMin Φ ≤ Real.sqrt ((Φ *ᵥ ((norm2 x)⁻¹ • x)) ⬝ᵥ (Φ *ᵥ ((norm2 x)⁻¹ • x))) := hle
              rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
                Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)] at hs
              have he : (Φ *ᵥ x) ⬝ᵥ (Φ *ᵥ x) = ∑ s, (Φ *ᵥ x) s ^ 2 := by simp [dotProduct, sq]
              rw [he] at hs
              rw [← le_div_iff₀ h]
              calc sigmaMin Φ ≤ _ := hs
                _ = _ := by rw [inv_mul_eq_div]
          open Matrix in
          have hsigpos : 0 < d → 0 < sigmaMin Φ := by
            intro hd
            have hdet : IsUnit (gram Φ (D 0)).det := isUnit_iff_ne_zero.2 (hA1.1 0)
            have hK0 : 0 ≤ opNormInf (gram Φ (D 0))⁻¹ * opNormInf (featuresOn Φ (D 0))ᵀ := by
              unfold opNormInf
              exact mul_nonneg (@norm_nonneg _ Matrix.linftyOpSeminormedAddCommGroup.toSeminormedAddGroup _)
                (@norm_nonneg _ Matrix.linftyOpSeminormedAddCommGroup.toSeminormedAddGroup _)
            set K := opNormInf (gram Φ (D 0))⁻¹ * opNormInf (featuresOn Φ (D 0))ᵀ with hKdef
            have hxK : ∀ x : Fin d → ℝ, ‖x‖ ≤ K * ‖Φ *ᵥ x‖ := by
              intro x
              have e : x = (gram Φ (D 0))⁻¹ *ᵥ ((featuresOn Φ (D 0))ᵀ *ᵥ (featuresOn Φ (D 0) *ᵥ x)) := by
                rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show (gram Φ (D 0))⁻¹ * (featuresOn Φ (D 0))ᵀ * featuresOn Φ (D 0) = (gram Φ (D 0))⁻¹ * gram Φ (D 0) from Matrix.mul_assoc _ _ _,
                  Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
              have h1 : ‖(gram Φ (D 0))⁻¹ *ᵥ ((featuresOn Φ (D 0))ᵀ *ᵥ (featuresOn Φ (D 0) *ᵥ x))‖ ≤
                  opNormInf (gram Φ (D 0))⁻¹ * ‖(featuresOn Φ (D 0))ᵀ *ᵥ (featuresOn Φ (D 0) *ᵥ x)‖ := by
                unfold opNormInf; exact Matrix.linfty_opNorm_mulVec _ _
              have h2 : ‖(featuresOn Φ (D 0))ᵀ *ᵥ (featuresOn Φ (D 0) *ᵥ x)‖ ≤
                  opNormInf (featuresOn Φ (D 0))ᵀ * ‖featuresOn Φ (D 0) *ᵥ x‖ := by
                unfold opNormInf; exact Matrix.linfty_opNorm_mulVec _ _
              have h3 : ‖featuresOn Φ (D 0) *ᵥ x‖ ≤ ‖Φ *ᵥ x‖ :=
                (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (Φ *ᵥ x) i.1
              have hA : 0 ≤ opNormInf (gram Φ (D 0))⁻¹ := by
                unfold opNormInf; exact @norm_nonneg _ Matrix.linftyOpSeminormedAddCommGroup.toSeminormedAddGroup _
              have hB : 0 ≤ opNormInf (featuresOn Φ (D 0))ᵀ := by
                unfold opNormInf; exact @norm_nonneg _ Matrix.linftyOpSeminormedAddCommGroup.toSeminormedAddGroup _
              calc ‖x‖ = _ := congrArg _ e
                _ ≤ _ := h1
                _ ≤ opNormInf (gram Φ (D 0))⁻¹ * (opNormInf (featuresOn Φ (D 0))ᵀ * ‖Φ *ᵥ x‖) :=
                  mul_le_mul_of_nonneg_left (le_trans h2 (mul_le_mul_of_nonneg_left h3 hB)) hA
                _ = K * ‖Φ *ᵥ x‖ := (mul_assoc _ _ _).symm
            have hN : ∀ y : S → ℝ, ‖y‖ ^ 2 ≤ y ⬝ᵥ y := by
              intro y
              have h0 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
              have : ‖y‖ ≤ Real.sqrt (y ⬝ᵥ y) := by
                refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun s => ?_
                rw [Real.norm_eq_abs, ← Real.sqrt_mul_self_eq_abs]
                exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ s))
              calc ‖y‖ ^ 2 ≤ Real.sqrt (y ⬝ᵥ y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
                _ = _ := Real.sq_sqrt h0
            have hX : ∀ x : Fin d → ℝ, x ⬝ᵥ x ≤ d * ‖x‖ ^ 2 := by
              intro x
              calc x ⬝ᵥ x = ∑ i, x i * x i := rfl
                _ ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
                  rw [← sq, ← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i) 2
                _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hden0 : 0 < (d:ℝ) * K ^ 2 + 1 := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg K)) one_pos
            have hb0 : 0 < 1 / ((d:ℝ) * K ^ 2 + 1) := one_div_pos.2 hden0
            refine lt_of_lt_of_le hb0 ?_
            have : Nonempty {x : Fin d → ℝ // x ⬝ᵥ x = 1} := ⟨⟨Pi.single ⟨0, hd⟩ 1, by simp⟩⟩
            apply le_ciInf
            rintro ⟨x, hx1⟩
            show 1 / ((d:ℝ) * K ^ 2 + 1) ≤ Real.sqrt ((Φ *ᵥ x) ⬝ᵥ (Φ *ᵥ x))
            have h0 : 0 ≤ (Φ *ᵥ x) ⬝ᵥ (Φ *ᵥ x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
            have hN2 := Real.sq_sqrt h0
            have e1 : (1:ℝ) ≤ d * K ^ 2 * Real.sqrt ((Φ *ᵥ x) ⬝ᵥ (Φ *ᵥ x)) ^ 2 := by
              have a1 := hX x
              have a2 : ‖x‖ ^ 2 ≤ K ^ 2 * ‖Φ *ᵥ x‖ ^ 2 := by
                rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hxK x) 2
              have a3 := hN (Φ *ᵥ x)
              rw [hN2]
              have a4 : (d:ℝ) * ‖x‖ ^ 2 ≤ d * (K ^ 2 * ‖Φ *ᵥ x‖ ^ 2) := mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg _)
              have a5 : (d:ℝ) * K ^ 2 * ‖Φ *ᵥ x‖ ^ 2 ≤ d * K ^ 2 * ((Φ *ᵥ x) ⬝ᵥ (Φ *ᵥ x)) := mul_le_mul_of_nonneg_left a3 (by positivity)
              have : (d:ℝ) * (K ^ 2 * ‖Φ *ᵥ x‖ ^ 2) = d * K ^ 2 * ‖Φ *ᵥ x‖ ^ 2 := (mul_assoc _ _ _).symm
              linarith
            by_contra hlt'
            have hlt := not_le.1 hlt'
            set N := Real.sqrt ((Φ *ᵥ x) ⬝ᵥ (Φ *ᵥ x))
            set b := 1 / ((d:ℝ) * K ^ 2 + 1) with hbdef
            have hb1 : b ≤ 1 := by rw [hbdef]; exact div_le_one_of_le₀ (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg K))) hden0.le
            have g1 : N ^ 2 ≤ b := by
              have : N * N < b * b := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlt
              have : b * b ≤ b := mul_le_of_le_one_left hb0.le hb1
              rw [sq]; linarith
            have g2 : (d:ℝ) * K ^ 2 * N ^ 2 ≤ d * K ^ 2 * b := mul_le_mul_of_nonneg_left g1 (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg K))
            have g3 : (d:ℝ) * K ^ 2 * b + b = 1 := by
              rw [show (d:ℝ) * K ^ 2 * b + b = ((d:ℝ) * K ^ 2 + 1) * b by ring, hbdef, mul_one_div_cancel hden0.ne']
            linarith
          have hsup2 : ∀ x : Fin d → ℝ, ‖x‖ ≤ norm2 x := by
            intro x
            refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun i => ?_)
            rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
            apply Real.sqrt_le_sqrt
            exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
          have h2sup : ∀ y : S → ℝ, Real.sqrt (∑ s, y s ^ 2) ≤ Real.sqrt (Fintype.card S) * ‖y‖ := by
            intro y
            rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_mul (by positivity)]
            apply Real.sqrt_le_sqrt
            calc ∑ i, y i ^ 2 ≤ ∑ _i : S, ‖y‖ ^ 2 := by
                  apply Finset.sum_le_sum; intro i _
                  have := norm_le_pi_norm y i
                  rw [Real.norm_eq_abs] at this
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
              _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hJθ : ∀ k, J k = Φ.mulVec (θ k) := by
            intro k; cases k with
            | zero => exact hrun.1
            | succ n => exact (hrun.2 n).2.2
          open Matrix in
          have hGDb : ∀ k, ‖Φ *ᵥ θ (k+1) - lsOp Φ (D k) *ᵥ noisyReturn M m H (J k) (μ (k + 1)) (w (k + 1))‖ ≤
              gdFactor Φ * alphaGD Φ D γ ^ η * ‖J k - lsOp Φ (D k) *ᵥ noisyReturn M m H (J k) (μ (k + 1)) (w (k + 1))‖ := by
            intro k
            have hdet : IsUnit (gram Φ (D k)).det := isUnit_iff_ne_zero.2 (hA1.1 k)
            set Jh := noisyReturn M m H (J k) (μ (k + 1)) (w (k + 1)) with hJhdef
            set θt := (gram Φ (D k))⁻¹ *ᵥ ((featuresOn Φ (D k))ᵀ *ᵥ (restrictTo (D k) *ᵥ Jh)) with hθt
            have hΦθt : Φ *ᵥ θt = lsOp Φ (D k) *ᵥ Jh := by
              simp only [hθt, lsOp, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            have hGθt : gram Φ (D k) *ᵥ θt = (featuresOn Φ (D k))ᵀ *ᵥ (restrictTo (D k) *ᵥ Jh) := by
              rw [hθt, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
            have hstep : ∀ θ' : Fin d → ℝ, gdStep Φ (D k) γ Jh θ' - θt = (1 - γ • gram Φ (D k)) *ᵥ (θ' - θt) := by
              intro θ'
              unfold gdStep
              rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← hGθt]
              have : (featuresOn Φ (D k))ᵀ * featuresOn Φ (D k) = gram Φ (D k) := rfl
              rw [this, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, smul_sub]
              abel
            have hit : ∀ n : ℕ, norm2 ((gdStep Φ (D k) γ Jh)^[n] (θ k) - θt) ≤ alphaGD Φ D γ ^ n * norm2 (θ k - θt) := by
              intro n
              induction n with
              | zero => simp
              | succ n ih =>
                rw [Function.iterate_succ_apply', hstep, pow_succ]
                calc _ ≤ alphaGD Φ D γ * norm2 ((gdStep Φ (D k) γ Jh)^[n] (θ k) - θt) := hcontr k _
                  _ ≤ alphaGD Φ D γ * (alphaGD Φ D γ ^ n * norm2 (θ k - θt)) := by gcongr
                  _ = _ := by ring
            have hθk1 : θ (k+1) = (gdStep Φ (D k) γ Jh)^[η] (θ k) := (hrun.2 k).2.1
            rw [← hΦθt, ← Matrix.mulVec_sub, hJθ k, ← Matrix.mulVec_sub]
            rcases Nat.eq_zero_or_pos d with hd | hd
            · subst hd
              have : θ (k+1) - θt = 0 := Subsingleton.elim _ _
              rw [this, Matrix.mulVec_zero, norm_zero]
              exact mul_nonneg (mul_nonneg hgdF0 (pow_nonneg hGD0 _)) (norm_nonneg _)
            · have hσ := hsigpos hd
              have e1 := hmvΦ (θ (k+1) - θt)
              have e2 := hsup2 (θ (k+1) - θt)
              have e3 := hit η
              rw [← hθk1] at e3
              have e4 := hsig (θ k - θt)
              have e5 := h2sup (Φ *ᵥ (θ k - θt))
              have hn : norm2 (θ k - θt) ≤ Real.sqrt (Fintype.card S) * ‖Φ *ᵥ (θ k - θt)‖ / sigmaMin Φ := by
                rw [le_div_iff₀ hσ]; linarith
              have hp : 0 ≤ alphaGD Φ D γ ^ η := pow_nonneg hGD0 _
              calc _ ≤ opNormInf Φ * ‖θ (k+1) - θt‖ := e1
                _ ≤ opNormInf Φ * (alphaGD Φ D γ ^ η * norm2 (θ k - θt)) := by
                  gcongr; exact le_trans e2 e3
                _ ≤ opNormInf Φ * (alphaGD Φ D γ ^ η * (Real.sqrt (Fintype.card S) * ‖Φ *ᵥ (θ k - θt)‖ / sigmaMin Φ)) := by
                  gcongr
                _ = _ := by unfold gdFactor; ring
          have hP0 : ∀ s a j, 0 ≤ M.P s a j := fun s a j => (M.kernel s a).1 j
          have hP1 : ∀ s a, ∑ j, M.P s a j = 1 := fun s a => (M.kernel s a).2
          have hPle : ∀ s a (f : S → ℝ) (C : ℝ), (∀ j, f j ≤ C) → ∑ j, M.P s a j * f j ≤ C := by
            intro s a f C h
            calc ∑ j, M.P s a j * f j ≤ ∑ j, M.P s a j * C :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hP0 s a j)
              _ = C := by rw [← Finset.sum_mul, hP1, one_mul]
          have hPge : ∀ s a (f : S → ℝ) (C : ℝ), (∀ j, C ≤ f j) → C ≤ ∑ j, M.P s a j * f j := by
            intro s a f C h
            calc C = ∑ j, M.P s a j * C := by rw [← Finset.sum_mul, hP1, one_mul]
              _ ≤ ∑ j, M.P s a j * f j :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hP0 s a j)
          have hpol : ∀ (μ' : S → A) (u : S → ℝ) s, policyOp M μ' u s = M.r s (μ' s) + M.α * ∑ j, M.P s (μ' s) j * u j := fun _ _ _ => rfl
          have hbel : ∀ (u : S → ℝ) s, bellmanOp M u s = Finset.univ.sup' Finset.univ_nonempty (fun a => M.r s a + M.α * ∑ j, M.P s a j * u j) := fun _ _ => rfl
          have hnormle : ∀ (u : S → ℝ) j, u j ≤ ‖u‖ := fun u j => le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u j)
          have hnormge : ∀ (u : S → ℝ) j, -‖u‖ ≤ u j := fun u j => by
            have := norm_le_pi_norm u j; rw [Real.norm_eq_abs] at this; linarith [neg_abs_le (u j)]
          have hnorm_of : ∀ (u : S → ℝ) (C : ℝ), 0 ≤ C → (∀ j, |u j| ≤ C) → ‖u‖ ≤ C := fun u C hC h =>
            (pi_norm_le_iff_of_nonneg hC).2 fun j => by rw [Real.norm_eq_abs]; exact h j
          -- one-step bounds
          have hstep : ∀ s a (u v : S → ℝ), |M.α * ∑ j, M.P s a j * u j - M.α * ∑ j, M.P s a j * v j| ≤ M.α * ‖u - v‖ := by
            intro s a u v
            have e : M.α * ∑ j, M.P s a j * u j - M.α * ∑ j, M.P s a j * v j = M.α * ∑ j, M.P s a j * (u - v) j := by
              simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
            rw [e, abs_mul, abs_of_pos hα0]
            apply mul_le_mul_of_nonneg_left _ hα0.le
            rw [abs_le]; constructor
            · exact hPge s a _ _ (fun j => hnormge _ j)
            · exact hPle s a _ _ (fun j => hnormle _ j)
          have hTμc : ∀ (μ' : S → A) (u v : S → ℝ), ‖policyOp M μ' u - policyOp M μ' v‖ ≤ M.α * ‖u - v‖ := by
            intro μ' u v
            apply hnorm_of _ _ (by positivity)
            intro s
            simp only [Pi.sub_apply, hpol]
            have := hstep s (μ' s) u v
            rwa [show M.r s (μ' s) + M.α * ∑ j, M.P s (μ' s) j * u j - (M.r s (μ' s) + M.α * ∑ j, M.P s (μ' s) j * v j) = M.α * ∑ j, M.P s (μ' s) j * u j - M.α * ∑ j, M.P s (μ' s) j * v j by ring]
          have hTc : ∀ u v : S → ℝ, ‖bellmanOp M u - bellmanOp M v‖ ≤ M.α * ‖u - v‖ := by
            have half : ∀ u v : S → ℝ, ∀ s, bellmanOp M u s ≤ bellmanOp M v s + M.α * ‖u - v‖ := by
              intro u v s
              rw [hbel, hbel]
              apply Finset.sup'_le
              intro a _
              have h1 := hstep s a u v
              have h2 : M.r s a + M.α * ∑ j, M.P s a j * v j ≤ Finset.univ.sup' Finset.univ_nonempty (fun a => M.r s a + M.α * ∑ j, M.P s a j * v j) :=
                Finset.le_sup' (fun a => M.r s a + M.α * ∑ j, M.P s a j * v j) (Finset.mem_univ a)
              have := (abs_le.1 h1).2
              linarith
            intro u v
            apply hnorm_of _ _ (by positivity)
            intro s
            simp only [Pi.sub_apply]
            rw [abs_le]; constructor
            · have := half v u s; rw [norm_sub_rev] at this; linarith
            · have := half u v s; linarith
          have hTμleT : ∀ (μ' : S → A) (u : S → ℝ) s, policyOp M μ' u s ≤ bellmanOp M u s := by
            intro μ' u s
            rw [hpol, hbel]
            exact Finset.le_sup' (fun a => M.r s a + M.α * ∑ j, M.P s a j * u j) (Finset.mem_univ (μ' s))
          have hTmono : ∀ u v : S → ℝ, (∀ s, u s ≤ v s) → ∀ s, bellmanOp M u s ≤ bellmanOp M v s := by
            intro u v h s
            rw [hbel, hbel]
            apply Finset.sup'_le
            intro a _
            apply Finset.le_sup'_of_le _ (Finset.mem_univ a)
            have : ∑ j, M.P s a j * u j ≤ ∑ j, M.P s a j * v j :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hP0 s a j)
            exact add_le_add_right (mul_le_mul_of_nonneg_left this hα0.le) _
          have hfix : ∀ μ' : S → A, policyOp M μ' (valueOf M μ') = valueOf M μ' := by
            intro μ'
            open FoundationsML.ReinforcementLearning in
            have hK : ∀ s s', InducedTransition (detPolicy μ') M.P s s' = M.P s (μ' s) s' := by
              intro s s'; simp [InducedTransition, detPolicy]
            open FoundationsML.ReinforcementLearning in
            have hR : ∀ s, InducedReward (detPolicy μ') M.r s = M.r s (μ' s) := by
              intro s; simp [InducedReward, detPolicy]
            open FoundationsML.ReinforcementLearning in
            have hocc : ∀ t s0 s', OccupationDist (detPolicy μ') M.P s0 (t+1) s' = ∑ j, M.P s0 (μ' s0) j * OccupationDist (detPolicy μ') M.P j t s' := by
              intro t; induction t with
              | zero =>
                intro s0 s'
                simp only [OccupationDist, hK]
                simp [Finset.sum_ite_eq', Finset.mem_univ, ite_mul, mul_ite]
              | succ t ih =>
                intro s0 s'
                rw [show OccupationDist (detPolicy μ') M.P s0 (t+1+1) s' = ∑ s, OccupationDist (detPolicy μ') M.P s0 (t+1) s * InducedTransition (detPolicy μ') M.P s s' from rfl]
                simp only [ih, hK, Finset.sum_mul, mul_assoc]
                rw [Finset.sum_comm]
                congr 1; funext j
                rw [← ih j s', show OccupationDist (detPolicy μ') M.P j (t+1) s' = ∑ s, OccupationDist (detPolicy μ') M.P j t s * InducedTransition (detPolicy μ') M.P s s' from rfl]
                simp only [hK, Finset.mul_sum]
            open FoundationsML.ReinforcementLearning in
            have hocc1 : ∀ t s0, (∀ s', 0 ≤ OccupationDist (detPolicy μ') M.P s0 t s') ∧ ∑ s', OccupationDist (detPolicy μ') M.P s0 t s' = 1 := by
              intro t; induction t with
              | zero =>
                intro s0
                refine ⟨fun s' => ?_, by simp [OccupationDist]⟩
                simp only [OccupationDist]; split_ifs <;> norm_num
              | succ t ih =>
                intro s0
                constructor
                · intro s'; rw [hocc]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hP0 _ _ _) ((ih j).1 s')
                · simp only [hocc]; rw [Finset.sum_comm]; simp only [← Finset.mul_sum, (ih _).2, mul_one, hP1]
            open FoundationsML.ReinforcementLearning in
            set g : ℕ → S → ℝ := fun t s => ∑ s', OccupationDist (detPolicy μ') M.P s t s' * InducedReward (detPolicy μ') M.r s' with hg
            have hg01 : ∀ t s, 0 ≤ g t s ∧ g t s ≤ 1 := by
              intro t s
              have h := hocc1 t s
              constructor
              · exact Finset.sum_nonneg fun j _ => mul_nonneg (h.1 j) (by rw [hR]; exact (M.r_mem _ _).1)
              · calc g t s ≤ ∑ s', OccupationDist (detPolicy μ') M.P s t s' * 1 :=
                      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by rw [hR]; exact (M.r_mem _ _).2) (h.1 j)
                  _ = 1 := by simp [h.2]
            have hgs : ∀ t s, g (t+1) s = ∑ j, M.P s (μ' s) j * g t j := by
              intro t s
              simp only [hg, hocc, Finset.sum_mul, Finset.mul_sum, mul_assoc]
              rw [Finset.sum_comm]
            have hg0 : ∀ s, g 0 s = M.r s (μ' s) := by
              intro s; simp [hg, OccupationDist, hR]
            have hV : ∀ s, valueOf M μ' s = ∑' t, M.α ^ t * g t s := fun s => rfl
            have hsum : ∀ s, Summable (fun t => M.α ^ t * g t s) := by
              intro s
              refine Summable.of_norm_bounded (summable_geometric_of_lt_one hα0.le hα1) (fun t => ?_)
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hα0 t), abs_of_nonneg (hg01 t s).1]
              exact mul_le_of_le_one_right (pow_pos hα0 t).le (hg01 t s).2
            funext s
            rw [hpol, hV, (hsum s).tsum_eq_zero_add]
            simp only [pow_zero, one_mul, hg0, hV]
            congr 1
            rw [Finset.mul_sum]
            simp_rw [← tsum_mul_left]
            rw [← Summable.tsum_finsetSum (fun j _ => ((hsum j).mul_left (M.P s (μ' s) j)).mul_left M.α)]
            congr 1; funext t
            rw [hgs, pow_succ, Finset.mul_sum]
            congr 1; funext j; ring
          have hTbox : ∀ v : S → ℝ, (∀ s, 0 ≤ v s ∧ v s ≤ 1 / (1 - M.α)) → ∀ s, 0 ≤ bellmanOp M v s ∧ bellmanOp M v s ≤ 1 / (1 - M.α) := by
            intro v hv s
            have h1a : 1 - M.α > 0 := by linarith
            have key : ∀ a, 0 ≤ M.r s a + M.α * ∑ j, M.P s a j * v j ∧ M.r s a + M.α * ∑ j, M.P s a j * v j ≤ 1 / (1 - M.α) := by
              intro a
              have hr := M.r_mem s a
              have l := hPge s a v 0 (fun j => (hv j).1)
              have u := hPle s a v _ (fun j => (hv j).2)
              have e : 1 + M.α * (1 / (1 - M.α)) = 1 / (1 - M.α) := by field_simp; ring
              exact ⟨add_nonneg hr.1 (mul_nonneg hα0.le l),
                le_trans (add_le_add hr.2 (mul_le_mul_of_nonneg_left u hα0.le)) e.le⟩
            rw [hbel]; constructor
            · obtain ⟨a⟩ := (inferInstance : Nonempty A)
              exact Finset.le_sup'_of_le _ (Finset.mem_univ a) (key a).1
            · exact Finset.sup'_le _ _ fun a _ => (key a).2
          have hVbox : ∀ (μ' : S → A) s, 0 ≤ valueOf M μ' s ∧ valueOf M μ' s ≤ 1 / (1 - M.α) := by
            intro μ'
            have h1a : 1 - M.α > 0 := by linarith
            obtain ⟨s1, -, hs1⟩ := Finset.exists_max_image Finset.univ (valueOf M μ') Finset.univ_nonempty
            obtain ⟨s2, -, hs2⟩ := Finset.exists_min_image Finset.univ (valueOf M μ') Finset.univ_nonempty
            have e1 := congrFun (hfix μ') s1
            have e2 := congrFun (hfix μ') s2
            rw [hpol] at e1 e2
            have u := hPle s1 (μ' s1) (valueOf M μ') _ (fun j => hs1 j (Finset.mem_univ _))
            have l := hPge s2 (μ' s2) (valueOf M μ') _ (fun j => hs2 j (Finset.mem_univ _))
            have hr1 := M.r_mem s1 (μ' s1)
            have hr2 := M.r_mem s2 (μ' s2)
            have top : valueOf M μ' s1 ≤ 1 / (1 - M.α) := by
              rw [le_div_iff₀ h1a]
              have u' := mul_le_mul_of_nonneg_left u hα0.le
              have hr12 := hr1.2
              clear * - u' hr12 e1
              linarith
            have bot : 0 ≤ valueOf M μ' s2 := by
              have l' := mul_le_mul_of_nonneg_left l hα0.le
              have hr21 := hr2.1
              refine le_of_mul_le_mul_left ?_ h1a
              clear * - l' hr21 e2
              linarith
            intro s
            exact ⟨le_trans bot (hs2 s (Finset.mem_univ _)), le_trans (hs1 s (Finset.mem_univ _)) top⟩
          have hJsdef : ∀ s, optValue M s = Finset.univ.sup' Finset.univ_nonempty (fun μ' : S → A => valueOf M μ' s) := fun _ => rfl
          have hVleJ : ∀ (μ' : S → A) s, valueOf M μ' s ≤ optValue M s := fun μ' s => by
            rw [hJsdef]; exact Finset.le_sup' (fun μ'' : S → A => valueOf M μ'' s) (Finset.mem_univ μ')
          have hJex : ∀ s, ∃ μ' : S → A, optValue M s = valueOf M μ' s := fun s => by
            obtain ⟨μ', -, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun μ'' : S → A => valueOf M μ'' s)
            exact ⟨μ', by rw [hJsdef]; exact h⟩
          have hJbox : ∀ s, 0 ≤ optValue M s ∧ optValue M s ≤ 1 / (1 - M.α) := fun s => by
            obtain ⟨μ', h⟩ := hJex s; rw [h]; exact hVbox μ' s
          have hbox0 : ∀ μ' : S → A, ‖valueOf M μ' - optValue M‖ ≤ 1 / (1 - M.α) := by
            intro μ'
            apply hnorm_of _ _ (by have : 1 - M.α > 0 := by linarith
                                   positivity)
            intro s; simp only [Pi.sub_apply]
            have := hVbox μ' s; have := hJbox s
            rw [abs_le]; constructor <;> linarith
          have hTJ : bellmanOp M (optValue M) = optValue M := by
            have hge : ∀ s, optValue M s ≤ bellmanOp M (optValue M) s := by
              intro s
              obtain ⟨μ', h⟩ := hJex s
              rw [h, ← hfix μ']
              refine le_trans ?_ (hTμleT μ' _ s)
              rw [hpol, hpol]
              have : ∑ j, M.P s (μ' s) j * valueOf M μ' j ≤ ∑ j, M.P s (μ' s) j * optValue M j :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hVleJ μ' j) (hP0 _ _ j)
              exact add_le_add_right (mul_le_mul_of_nonneg_left this hα0.le) _
            have hg : ∀ s, ∃ a, bellmanOp M (optValue M) s = M.r s a + M.α * ∑ j, M.P s a j * optValue M j := by
              intro s
              obtain ⟨a, -, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a => M.r s a + M.α * ∑ j, M.P s a j * optValue M j)
              exact ⟨a, by rw [hbel]; exact h⟩
            choose μg hμg using hg
            -- e = J* - V μg ≥ 0, and e ≤ α max e
            obtain ⟨s1, -, hs1⟩ := Finset.exists_max_image Finset.univ (fun s => optValue M s - valueOf M μg s) Finset.univ_nonempty
            have hle1 : optValue M s1 - valueOf M μg s1 ≤ 0 := by
              have e1 := hge s1
              rw [hμg s1] at e1
              have e2 := congrFun (hfix μg) s1
              rw [hpol] at e2
              have := hPle s1 (μg s1) (fun j => optValue M j - valueOf M μg j) _ (fun j => hs1 j (Finset.mem_univ _))
              simp only [mul_sub, Finset.sum_sub_distrib] at this
              have this' := mul_le_mul_of_nonneg_left this hα0.le
              have h1a : 0 < 1 - M.α := sub_pos.2 hα1
              refine le_of_mul_le_mul_left ?_ h1a
              clear * - this' e1 e2
              linarith
            have hJleV : ∀ s, optValue M s ≤ valueOf M μg s := fun s => by
              have := hs1 s (Finset.mem_univ _); linarith
            funext s
            apply le_antisymm _ (hge s)
            rw [hμg s]
            have : ∑ j, M.P s (μg s) j * optValue M j ≤ ∑ j, M.P s (μg s) j * valueOf M μg j :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hJleV j) (hP0 _ _ j)
            have h2 := hVleJ μg s
            have e := congrFun (hfix μg) s
            rw [hpol] at e
            have this' := mul_le_mul_of_nonneg_left this hα0.le
            clear * - this' h2 e
            linarith
          have hTnJ : ∀ n, (bellmanOp M)^[n] (optValue M) = optValue M := fun n => Function.iterate_fixed hTJ n
          have hTnc : ∀ n (u v : S → ℝ), ‖(bellmanOp M)^[n] u - (bellmanOp M)^[n] v‖ ≤ M.α ^ n * ‖u - v‖ := by
            intro n; induction n with
            | zero => intro u v; simp
            | succ n ih =>
              intro u v
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              calc _ ≤ M.α * ‖(bellmanOp M)^[n] u - (bellmanOp M)^[n] v‖ := hTc _ _
                _ ≤ M.α * (M.α ^ n * ‖u - v‖) := mul_le_mul_of_nonneg_left (ih u v) hα0.le
                _ = _ := by ring
          have hTnV : ∀ (μ' : S → A) n s, (bellmanOp M)^[n] (valueOf M μ') s ≤ (bellmanOp M)^[n+1] (valueOf M μ') s := by
            intro μ' n; induction n with
            | zero => intro s; simp only [Function.iterate_zero, id, zero_add, Function.iterate_one]
                      conv_lhs => rw [← hfix μ']
                      exact hTμleT μ' _ s
            | succ n ih =>
              intro s
              rw [Function.iterate_succ_apply' _ (n), Function.iterate_succ_apply' _ (n+1)]
              exact hTmono _ _ ih s
          have hTnV' : ∀ (μ' : S → A) n s, valueOf M μ' s ≤ (bellmanOp M)^[n] (valueOf M μ') s := by
            intro μ' n; induction n with
            | zero => intro s; simp
            | succ n ih => intro s; exact le_trans (ih s) (hTnV μ' n s)
          have heq15 : ∀ k, ‖valueOf M (μ (k+1)) - optValue M‖ ≤ M.α ^ H * ‖valueOf M (μ k) - optValue M‖ + (2 * M.α ^ H * ‖J k - valueOf M (μ k)‖ + εLA) / (1 - M.α) := by
            intro k
            have hLA := (hrun.2 k).1
            unfold IsLookahead at hLA
            clear * - hLA hα0 hα1 hH hTnc hTnV hfix hpol hPge hnorm_of hVleJ hTnJ hnormge hnormle
            set T := bellmanOp M with hT
            set Jk := J k
            set Vk := valueOf M (μ k)
            set μ' := μ (k+1)
            set V' := valueOf M μ'
            set X := T^[H-1] Jk with hX
            set δ := ‖Jk - Vk‖
            set a := ‖Vk - optValue M‖
            have h1a : 1 - M.α > 0 := by linarith
            have hHs : H = (H - 1) + 1 := by omega
            have hTX : T^[H] Jk = T X := by
              rw [hX, ← Function.iterate_succ_apply' T (H-1)]; congr 1
            have hαH : M.α ^ H = M.α * M.α ^ (H-1) := by rw [← pow_succ']; congr 1
            -- pointwise facts
            have pLA : ∀ s, T X s - εLA ≤ policyOp M μ' X s := by
              intro s; have := hnormge (T^[H] Jk - policyOp M μ' X) s
              simp only [Pi.sub_apply] at this; rw [hTX] at this
              have h2 := hnormle (T^[H] Jk - policyOp M μ' X) s
              simp only [Pi.sub_apply] at h2; rw [hTX] at h2 hLA; linarith
            have pTX : ∀ s, -((M.α ^ H + M.α ^ (H-1)) * δ) ≤ T X s - X s := by
              intro s
              have c1 := hTnc H Jk Vk
              have c2 := hTnc (H-1) Jk Vk
              have d1 := hnormge (T^[H] Jk - T^[H] Vk) s
              have d2 := hnormle (T^[H-1] Jk - T^[H-1] Vk) s
              simp only [Pi.sub_apply] at d1 d2
              have m := hTnV (μ k) (H-1) s
              rw [← hHs] at m
              rw [← hTX]
              have : M.α ^ H * ‖Jk - Vk‖ + M.α ^ (H-1) * ‖Jk - Vk‖ = (M.α ^ H + M.α ^ (H-1)) * δ := by ring
              linarith
            set c := (M.α ^ H + M.α ^ (H-1)) * δ + εLA with hc
            obtain ⟨s0, -, hs0⟩ := Finset.exists_min_image Finset.univ (fun s => V' s - X s) Finset.univ_nonempty
            have hy : ∀ s, M.α * ∑ j, M.P s (μ' s) j * (V' j - X j) - c ≤ V' s - X s := by
              intro s
              have e := congrFun (hfix μ') s
              have := pLA s; have := pTX s
              have ee : V' s - X s = (policyOp M μ' V' s - policyOp M μ' X s) + (policyOp M μ' X s - X s) := by
                rw [e]; ring
              rw [ee, hpol, hpol]
              simp only [mul_sub, Finset.sum_sub_distrib]
              rw [hpol] at *
              linarith
            have hm0 : -(c / (1 - M.α)) ≤ V' s0 - X s0 := by
              have := hy s0
              have := hPge s0 (μ' s0) (fun j => V' j - X j) _ (fun j => hs0 j (Finset.mem_univ _))
              have h4 := mul_le_mul_of_nonneg_left this hα0.le
              have h3 : -c ≤ (V' s0 - X s0) * (1 - M.α) := by
                have h5 := hy s0
                clear * - h4 h5
                linarith
              have : -(c / (1 - M.α)) = (-c) / (1 - M.α) := by ring
              rw [this, div_le_iff₀ h1a]; linarith
            have hfin : ∀ s, optValue M s - V' s ≤ M.α ^ H * a + (2 * M.α ^ H * δ + εLA) / (1 - M.α) := by
              intro s
              have q1 : policyOp M μ' X s - V' s ≤ M.α * (c / (1 - M.α)) := by
                have e : policyOp M μ' V' s = V' s := congrFun (hfix μ') s
                have := hPge s (μ' s) (fun j => V' j - X j) _ (fun j => le_trans hm0 (hs0 j (Finset.mem_univ _)))
                conv_lhs => rw [← e]
                rw [hpol, hpol]; simp only [mul_sub, Finset.sum_sub_distrib] at this ⊢
                have h4 := mul_le_mul_of_nonneg_left this hα0.le
                have : M.α * (-(c / (1 - M.α))) = -(M.α * (c / (1 - M.α))) := by ring
                linarith
              have q2 : T X s - policyOp M μ' X s ≤ εLA := by have := pLA s; linarith
              have q3 : optValue M s - T X s ≤ M.α ^ H * a + M.α ^ H * δ := by
                rw [← hTX]
                have c1 := hnormle (T^[H] (optValue M) - T^[H] Vk) s
                have c2 := hnormle (T^[H] Vk - T^[H] Jk) s
                simp only [Pi.sub_apply] at c1 c2
                rw [hTnJ] at c1
                have n1 := hTnc H (optValue M) Vk
                have n2 := hTnc H Vk Jk
                rw [hTnJ, norm_sub_rev (optValue M) Vk] at n1
                rw [norm_sub_rev Vk Jk] at n2
                linarith
              have alg : M.α ^ H * a + M.α ^ H * δ + εLA + M.α * (c / (1 - M.α)) = M.α ^ H * a + (2 * M.α ^ H * δ + εLA) / (1 - M.α) := by
                rw [hc, hαH]; field_simp; ring
              linarith
            apply hnorm_of _ _ (by have : 0 ≤ εLA := le_trans (norm_nonneg _) hLA
                                   positivity)
            intro s; simp only [Pi.sub_apply]
            rw [abs_le]; constructor
            · linarith [hfin s]
            · have : V' s ≤ optValue M s := hVleJ μ' s
              have : 0 ≤ M.α ^ H * a + (2 * M.α ^ H * δ + εLA) / (1 - M.α) := by
                have : 0 ≤ εLA := le_trans (norm_nonneg _) hLA
                positivity
              linarith
          open Matrix in
          have hTμn : ∀ (μ' : S → A) (n : ℕ) (u v : S → ℝ), ‖(policyOp M μ')^[n] u - (policyOp M μ')^[n] v‖ ≤ M.α ^ n * ‖u - v‖ := by
            intro μ' n
            induction n with
            | zero => intro u v; simp
            | succ n ih =>
              intro u v
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
              calc _ ≤ M.α * ‖(policyOp M μ')^[n] u - (policyOp M μ')^[n] v‖ := hTμc _ _ _
                _ ≤ M.α * (M.α ^ n * ‖u - v‖) := by gcongr; exact ih u v
                _ = _ := by ring
          open Matrix in
          have hTn : ∀ (n : ℕ) (u v : S → ℝ), ‖(bellmanOp M)^[n] u - (bellmanOp M)^[n] v‖ ≤ M.α ^ n * ‖u - v‖ := hTnc
          open Matrix in
          have hTnbox : ∀ (n : ℕ) (v : S → ℝ), (∀ s, 0 ≤ v s ∧ v s ≤ 1 / (1 - M.α)) → ∀ s, 0 ≤ (bellmanOp M)^[n] v s ∧ (bellmanOp M)^[n] v s ≤ 1 / (1 - M.α) := by
            intro n
            induction n with
            | zero => intro v hv; simpa using hv
            | succ n ih =>
              intro v hv
              rw [Function.iterate_succ_apply']
              exact hTbox _ (ih v hv)
          open Matrix in
          have hboxd : ∀ u v : S → ℝ, (∀ s, 0 ≤ u s ∧ u s ≤ 1 / (1 - M.α)) → (∀ s, 0 ≤ v s ∧ v s ≤ 1 / (1 - M.α)) → ‖u - v‖ ≤ 1 / (1 - M.α) := by
            intro u v hu hv
            have : 0 < 1 - M.α := by linarith
            refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun s => ?_)
            rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_le_iff]
            have := hu s; have := hv s
            constructor <;> linarith
          open Matrix in
          have hLS : ∀ k, ‖lsOp Φ (D k) *ᵥ noisyReturn M m H (J k) (μ (k + 1)) (w (k + 1)) - valueOf M (μ (k + 1))‖ ≤
              betaLS M Φ D m H * ‖J k - valueOf M (μ k)‖ + tauLS M Φ D m H εPE := by
            intro k
            have hJh : noisyReturn M m H (J k) (μ (k + 1)) (w (k + 1)) =
                (policyOp M (μ (k+1)))^[m] ((bellmanOp M)^[H - 1] (J k)) + w (k + 1) := rfl
            have hVfix : (policyOp M (μ (k+1)))^[m] (valueOf M (μ (k+1))) = valueOf M (μ (k+1)) :=
              Function.iterate_fixed (hfix _) m
            have hsplit : lsOp Φ (D k) *ᵥ noisyReturn M m H (J k) (μ (k + 1)) (w (k + 1)) - valueOf M (μ (k + 1)) =
                lsOp Φ (D k) *ᵥ ((policyOp M (μ (k+1)))^[m] ((bellmanOp M)^[H - 1] (J k)) - (policyOp M (μ (k+1)))^[m] (valueOf M (μ (k+1))))
                + (lsOp Φ (D k) *ᵥ valueOf M (μ (k + 1)) - valueOf M (μ (k + 1))) + lsOp Φ (D k) *ᵥ w (k + 1) := by
              rw [hJh, hVfix, Matrix.mulVec_add, Matrix.mulVec_sub]; abel
            have hX : ‖(bellmanOp M)^[H - 1] (J k) - valueOf M (μ (k+1))‖ ≤ M.α ^ (H - 1) * ‖J k - valueOf M (μ k)‖ + 1 / (1 - M.α) := by
              have e : (bellmanOp M)^[H - 1] (J k) - valueOf M (μ (k+1)) =
                  ((bellmanOp M)^[H - 1] (J k) - (bellmanOp M)^[H - 1] (valueOf M (μ k))) + ((bellmanOp M)^[H - 1] (valueOf M (μ k)) - valueOf M (μ (k+1))) := by abel
              rw [e]
              refine le_trans (norm_add_le _ _) (add_le_add (hTn _ _ _) (hboxd _ _ (hTnbox _ _ (hVbox _)) (hVbox _)))
            have h1 := hmv (lsOp Φ (D k)) ((policyOp M (μ (k+1)))^[m] ((bellmanOp M)^[H - 1] (J k)) - (policyOp M (μ (k+1)))^[m] (valueOf M (μ (k+1))))
            have h2 := hTμn (μ (k+1)) m ((bellmanOp M)^[H - 1] (J k)) (valueOf M (μ (k+1)))
            have h3 := hmv (lsOp Φ (D k)) (w (k+1))
            have h4 := hAppk k (μ (k+1))
            have h5 := hFVk k
            have h6 := hA1.2.2 (k+1)
            have h0 := hopnL (D k)
            rw [hsplit]
            have hpow : M.α ^ (m + H - 1) = M.α ^ m * M.α ^ (H - 1) := by rw [← pow_add]; congr 1; omega
            have hαm : 0 ≤ M.α ^ m := by positivity
            have hαH : 0 ≤ M.α ^ (H-1) := by positivity
            have hd0 : 0 ≤ ‖J k - valueOf M (μ k)‖ := norm_nonneg _
            have hq : 0 < 1 - M.α := by linarith
            have hA : ‖lsOp Φ (D k) *ᵥ ((policyOp M (μ (k+1)))^[m] ((bellmanOp M)^[H - 1] (J k)) - (policyOp M (μ (k+1)))^[m] (valueOf M (μ (k+1))))‖
                ≤ deltaFV Φ D * (M.α ^ m * (M.α ^ (H - 1) * ‖J k - valueOf M (μ k)‖ + 1 / (1 - M.α))) := by
              refine le_trans h1 ?_
              apply mul_le_mul h5 _ (norm_nonneg _) hFV0
              exact le_trans h2 (mul_le_mul_of_nonneg_left hX hαm)
            have hB : ‖lsOp Φ (D k) *ᵥ w (k + 1)‖ ≤ deltaFV Φ D * εPE := by
              refine le_trans h3 ?_
              exact mul_le_mul h5 h6 (norm_nonneg _) hFV0
            have hC : 0 ≤ M.α ^ (m + H - 1) / (1 - M.α) * deltaFV Φ D := by positivity
            calc _ ≤ _ := norm_add_le _ _
              _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
              _ ≤ deltaFV Φ D * (M.α ^ m * (M.α ^ (H - 1) * ‖J k - valueOf M (μ k)‖ + 1 / (1 - M.α))) + deltaApp M Φ D + deltaFV Φ D * εPE := by
                gcongr
              _ ≤ _ := by
                have e1 : deltaFV Φ D * (M.α ^ m * (M.α ^ (H - 1) * ‖J k - valueOf M (μ k)‖ + 1 / (1 - M.α))) =
                    betaLS M Φ D m H * ‖J k - valueOf M (μ k)‖ + M.α ^ m / (1 - M.α) * deltaFV Φ D := by
                  unfold betaLS; rw [hpow]; ring
                have e2 : tauLS M Φ D m H εPE = M.α ^ m / (1 - M.α) * deltaFV Φ D + M.α ^ (m + H - 1) / (1 - M.α) * deltaFV Φ D
                    + deltaApp M Φ D + deltaFV Φ D * εPE := by unfold tauLS; ring
                rw [e1, e2]; linarith
          open Matrix in
          have hrec : ∀ k, ‖J (k+1) - valueOf M (μ (k+1))‖ ≤ betaGD M Φ D m H γ η * ‖J k - valueOf M (μ k)‖ + tauGD M Φ D m H εPE γ η := by
            intro k
            have a1 := hLS k
            have a2 := hGDb k
            rw [← hJθ (k+1)] at a2
            set L := lsOp Φ (D k) *ᵥ noisyReturn M m H (J k) (μ (k + 1)) (w (k + 1))
            set δ := ‖J k - valueOf M (μ k)‖
            have a3 : ‖J k - L‖ ≤ δ + 1 / (1 - M.α) + (betaLS M Φ D m H * δ + tauLS M Φ D m H εPE) := by
              have e : J k - L = (J k - valueOf M (μ k)) + (valueOf M (μ k) - valueOf M (μ (k+1))) + (valueOf M (μ (k+1)) - L) := by abel
              rw [e]
              refine le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _) (add_le_add le_rfl (hboxd _ _ (hVbox _) (hVbox _)))) ?_)
              rw [norm_sub_rev]; exact a1
            have hg : 0 ≤ gdFactor Φ * alphaGD Φ D γ ^ η := mul_nonneg hgdF0 (pow_nonneg hGD0 _)
            have e : J (k+1) - valueOf M (μ (k+1)) = (J (k+1) - L) + (L - valueOf M (μ (k+1))) := by abel
            rw [e]
            have hq : 0 < 1 - M.α := by linarith
            have htail : Real.sqrt (Fintype.card S) * opNormInf Φ / ((1 - M.α) * sigmaMin Φ) * alphaGD Φ D γ ^ η
                = gdFactor Φ * alphaGD Φ D γ ^ η * (1 / (1 - M.α)) := by
              unfold gdFactor; rw [mul_comm (1 - M.α), ← div_div]; ring
            calc _ ≤ ‖J (k+1) - L‖ + ‖L - valueOf M (μ (k+1))‖ := norm_add_le _ _
              _ ≤ gdFactor Φ * alphaGD Φ D γ ^ η * (δ + 1 / (1 - M.α) + (betaLS M Φ D m H * δ + tauLS M Φ D m H εPE))
                  + (betaLS M Φ D m H * δ + tauLS M Φ D m H εPE) := by
                exact add_le_add (le_trans a2 (mul_le_mul_of_nonneg_left a3 hg)) a1
              _ = _ := by
                unfold betaGD tauGD
                rw [htail]; ring
          -- FINAL ASSEMBLY
          have hεLA : 0 ≤ εLA := le_trans (norm_nonneg _) (hrun.2 0).1
          clear * - hα0 hα1 hH hεLA hτ0 hβ0 hβ1 hrec heq15 hbox0
          have hαH0 : 0 < M.α ^ H := pow_pos hα0 H
          have hαH1 : M.α ^ H < 1 := pow_lt_one₀ hα0.le hα1 (by omega)
          set β := betaGD M Φ D m H γ η with hβdef
          set τ := tauGD M Φ D m H εPE γ η with hτdef
          set c := τ / (1 - β) with hcdef
          have hc0 : 0 ≤ c := div_nonneg hτ0 (by linarith)
          have hcβ : β * c + τ = c := by
            have hne : (1 - β) ≠ 0 := by linarith
            rw [hcdef]; field_simp; ring
          have hδ : ∀ k, ‖J k - valueOf M (μ k)‖ ≤ β ^ k * ‖J 0 - valueOf M (μ 0)‖ + c := by
            intro k
            induction k with
            | zero => simp; exact hc0
            | succ n ih =>
              calc ‖J (n+1) - valueOf M (μ (n+1))‖ ≤ β * ‖J n - valueOf M (μ n)‖ + τ := hrec n
                _ ≤ β * (β ^ n * ‖J 0 - valueOf M (μ 0)‖ + c) + τ := add_le_add (mul_le_mul_of_nonneg_left ih hβ0) le_rfl
                _ = β ^ (n+1) * ‖J 0 - valueOf M (μ 0)‖ + (β * c + τ) := by ring
                _ = _ := by rw [hcβ]
          set E := (2 * M.α ^ H * c + εLA) / ((1 - M.α ^ H) * (1 - M.α)) with hEdef
          set B := 2 * M.α ^ H * ‖valueOf M (μ 0) - J 0‖ / (1 - M.α) with hBdef
          set q := max (M.α ^ H) β with hqdef
          have hq1 : M.α ^ H ≤ q := le_max_left _ _
          have hq2 : β ≤ q := le_max_right _ _
          have hB0 : 0 ≤ B := div_nonneg (mul_nonneg (mul_nonneg zero_le_two hαH0.le) (norm_nonneg _)) (by linarith)
          have hE0 : 0 ≤ E := div_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hαH0.le) hc0) hεLA) (mul_nonneg (by linarith) (by linarith))
          have hEeq : M.α ^ H * E + (2 * M.α ^ H * c + εLA) / (1 - M.α) = E := by
            rw [hEdef]; have : (1 - M.α ^ H) ≠ 0 := by linarith
            have : (1 - M.α) ≠ 0 := by linarith
            field_simp; ring
          have hmain : ∀ k : ℕ, ‖valueOf M (μ k) - optValue M‖ ≤
              M.α ^ (k * H) / (1 - M.α) + B * k * q ^ (k - 1) + E := by
            intro k
            induction k with
            | zero =>
              simp
              have := hbox0 (μ 0)
              rw [one_div] at this
              linarith
            | succ n ih =>
              have h15 := heq15 n
              have hd := hδ n
              have hJ : ‖J 0 - valueOf M (μ 0)‖ = ‖valueOf M (μ 0) - J 0‖ := norm_sub_rev _ _
              rw [hJ] at hd
              have hpow : M.α ^ ((n+1) * H) = M.α ^ H * M.α ^ (n * H) := by
                rw [← pow_add]; congr 1; ring
              have hkey : M.α ^ H * (B * n * q ^ (n - 1)) + B * β ^ n ≤ B * ((n:ℕ) + 1 : ℕ) * q ^ (n + 1 - 1) := by
                have hβn : β ^ n ≤ q ^ n := pow_le_pow_left₀ hβ0 hq2 n
                rcases Nat.eq_zero_or_pos n with h0 | hpos
                · subst h0; simp
                · have : q ^ n = q * q ^ (n - 1) := by
                    rw [← pow_succ']; congr 1; omega
                  have hqn1 : 0 ≤ q ^ (n - 1) := pow_nonneg (le_trans hαH0.le hq1) _
                  simp only [Nat.add_sub_cancel]
                  push_cast
                  have h1 : M.α ^ H * (B * n * q ^ (n - 1)) ≤ B * n * q ^ n := by
                    rw [this]
                    have h3 := mul_le_mul_of_nonneg_right hq1 (mul_nonneg (mul_nonneg hB0 (Nat.cast_nonneg n)) hqn1)
                    calc _ ≤ q * (B * n * q ^ (n - 1)) := h3
                      _ = _ := by ring
                  have h2 : B * β ^ n ≤ B * q ^ n := mul_le_mul_of_nonneg_left hβn hB0
                  have ex : B * (↑n + 1) * q ^ n = B * n * q ^ n + B * q ^ n := by ring
                  linarith
              have hstep : ‖valueOf M (μ (n+1)) - optValue M‖ ≤ M.α ^ H * (M.α ^ (n * H) / (1 - M.α) + B * n * q ^ (n - 1) + E)
                  + (2 * M.α ^ H * (β ^ n * ‖valueOf M (μ 0) - J 0‖ + c) + εLA) / (1 - M.α) := by
                refine le_trans h15 ?_
                gcongr
              have hsplit : (2 * M.α ^ H * (β ^ n * ‖valueOf M (μ 0) - J 0‖ + c) + εLA) / (1 - M.α)
                  = B * β ^ n + (2 * M.α ^ H * c + εLA) / (1 - M.α) := by
                rw [hBdef]; ring
              rw [hsplit] at hstep
              rw [hpow]
              have ex : M.α ^ H * (M.α ^ (n * H) / (1 - M.α) + B * n * q ^ (n - 1) + E) = M.α ^ H * M.α ^ (n * H) / (1 - M.α) + M.α ^ H * (B * n * q ^ (n - 1)) + M.α ^ H * E := by ring
              linarith
          exact hmain k
