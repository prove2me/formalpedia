-- Prove2me | solution 1 for LookaheadAPI.LeastSquares.Supplement.appendix_e_recursion
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:28:52.485006+00:00
-- url     : https://prove2.me/submissions/38f117b7-8a62-43c2-9ed0-77af680f88a8

import Mathlib
import Definitions.hex_8c.hex_8b.Def_LookaheadAPI_LeastSquares_MDP
import Definitions.hex_e2.hex_fa.Def_LookaheadAPI_LeastSquares_LSOperator
import Definitions.hex_3a.hex_76.Def_LookaheadAPI_LeastSquares_Algorithms
import Definitions.hex_b0.hex_81.Def_LookaheadAPI_LeastSquares_Supplement_Algorithm4
import Definitions.hex_1d.hex_5f.Def_LookaheadAPI_LeastSquares_Supplement_GDConstants

open LookaheadAPI
open LookaheadAPI.LeastSquares
open LookaheadAPI.LeastSquares.Supplement

/-- Appendix E, the recursion `δ_k ≤ β δ_{k−1} + τ` (arXiv:2109.13419v7, pp. 25–26; the `β` and
`τ` of (12), p. 17): for every run of Algorithm 4 under Assumption 1 (with `μ_0` any deterministic
policy) and every `k ≥ 0`,
`‖J^{μ_{k+1}} − J_{k+1}‖_∞ ≤ β ‖J_k − J^{μ_k}‖_∞ + τ`, where
`β = α^{m+H−1}δ_FV + (√|𝒮|‖Φ‖_∞/σ_{min,Φ}) α_{GD,γ}^η (α^{m+H−1}δ_FV + 1)` and
`τ = (1 + (√|𝒮|‖Φ‖_∞/σ_{min,Φ}) α_{GD,γ}^η)((α^m + α^{m+H−1})/(1−α) δ_FV + δ_app + δ_FV ε_PE)
  + (√|𝒮|‖Φ‖_∞/((1−α)σ_{min,Φ})) α_{GD,γ}^η`. No condition on `γ` or `η` is assumed. -/
theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
    [DecidableEq A] [Nonempty A] (M : MDP S A) {d : ℕ} (Φ : Matrix S (Fin d) ℝ)
    (D : ℕ → Finset S) (m H : ℕ) (hH : 1 ≤ H) (εLA εPE γ : ℝ) (η : ℕ)
    (J : ℕ → S → ℝ) (μ : ℕ → S → A) (w : ℕ → S → ℝ) (θ : ℕ → Fin d → ℝ)
    (hA1 : Assumption1 Φ D w εPE)
    (hrun : IsRunAlg4 M Φ D m H εLA γ η J μ w θ) (k : ℕ) :
    ‖valueOf M (μ (k + 1)) - J (k + 1)‖ ≤
      betaGD M Φ D m H γ η * ‖J k - valueOf M (μ k)‖ + tauGD M Φ D m H εPE γ η := by
        classical
        have hα0 := M.α_pos
        have hα1 := M.α_lt_one
        have h1α : 0 < 1 - M.α := by linarith
        -- discounted averages
        have hP0 : ∀ s a j, 0 ≤ M.P s a j := fun s a j => (M.kernel s a).1 j
        have hP1 : ∀ s a, ∑ j, M.P s a j = 1 := fun s a => (M.kernel s a).2
        have havg : ∀ s a (x : S → ℝ) (c : ℝ), (∀ j, x j ≤ c) → ∑ j, M.P s a j * x j ≤ c := by
          intro s a x c hx
          calc ∑ j, M.P s a j * x j ≤ ∑ j, M.P s a j * c :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j) (hP0 s a j)
            _ = c := by rw [← Finset.sum_mul, hP1, one_mul]
        have havg0 : ∀ s a (x : S → ℝ), (∀ j, 0 ≤ x j) → 0 ≤ ∑ j, M.P s a j * x j := by
          intro s a x hx
          exact Finset.sum_nonneg fun j _ => mul_nonneg (hP0 s a j) (hx j)
        -- Occupation distributions
        have hind : ∀ (ν : S → A) (s j : S),
            FoundationsML.ReinforcementLearning.InducedTransition (detPolicy ν) M.P s j
              = M.P s (ν s) j := by
          intro ν s j
          simp [FoundationsML.ReinforcementLearning.InducedTransition, detPolicy]
        have hrew : ∀ (ν : S → A) (s : S),
            FoundationsML.ReinforcementLearning.InducedReward (detPolicy ν) M.r s = M.r s (ν s) := by
          intro ν s
          simp [FoundationsML.ReinforcementLearning.InducedReward, detPolicy]
        -- fixed point of the policy operator
        have hfix : ∀ ν : S → A, policyOp M ν (valueOf M ν) = valueOf M ν := by
          intro ν
          let occ : S → ℕ → S → ℝ :=
            FoundationsML.ReinforcementLearning.OccupationDist (detPolicy ν) M.P
          have occ0 : ∀ s j, occ s 0 j = if j = s then 1 else 0 := fun s j => rfl
          have occS : ∀ s t j, occ s (t+1) j = ∑ i, occ s t i * M.P i (ν i) j := by
            intro s t j
            show ∑ i, occ s t i * _ = _
            simp only [hind]
          have occS' : ∀ t s j, occ s (t+1) j = ∑ i, M.P s (ν s) i * occ i t j := by
            intro t
            induction t with
            | zero =>
              intro s j
              rw [occS]
              simp [occ0]
            | succ t ih =>
              intro s j
              rw [occS]
              rw [Finset.sum_congr rfl (fun i _ => by rw [ih s i])]
              simp only [occS _ t, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              refine Finset.sum_congr rfl fun l _ => ?_
              ring
          have occnn : ∀ t s j, 0 ≤ occ s t j := by
            intro t
            induction t with
            | zero => intro s j; rw [occ0]; split_ifs <;> norm_num
            | succ t ih =>
              intro s j; rw [occS]
              exact Finset.sum_nonneg fun i _ => mul_nonneg (ih s i) (hP0 _ _ _)
          have occ1 : ∀ t s, ∑ j, occ s t j = 1 := by
            intro t
            induction t with
            | zero => intro s; simp [occ0]
            | succ t ih =>
              intro s
              simp only [occS]
              rw [Finset.sum_comm]
              simp only [← Finset.mul_sum, hP1, mul_one, ih]
          let R : S → ℕ → ℝ := fun s t => ∑ j, occ s t j * M.r j (ν j)
          have R0 : ∀ s, R s 0 = M.r s (ν s) := by intro s; simp [R, occ0]
          have RS : ∀ s t, R s (t+1) = ∑ i, M.P s (ν s) i * R i t := by
            intro s t
            simp only [R, occS', Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
            ring
          have Rnn : ∀ s t, 0 ≤ R s t := fun s t =>
            Finset.sum_nonneg fun j _ => mul_nonneg (occnn t s j) (M.r_mem _ _).1
          have Rle : ∀ s t, R s t ≤ 1 := by
            intro s t
            calc R s t ≤ ∑ j, occ s t j := Finset.sum_le_sum fun j _ =>
                  mul_le_of_le_one_right (occnn t s j) (M.r_mem _ _).2
              _ = 1 := occ1 t s
          have hV : ∀ s, valueOf M ν s = ∑' t : ℕ, M.α ^ t * R s t := by
            intro s
            show ∑' t : ℕ, M.α ^ t * ∑ j, occ s t j * _ = _
            simp only [hrew, R]
          have hsum : ∀ s, Summable fun t : ℕ => M.α ^ t * R s t := by
            intro s
            refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hα0.le t) (Rnn s t))
              (fun t => mul_le_of_le_one_right (pow_nonneg hα0.le t) (Rle s t))
              (summable_geometric_of_lt_one hα0.le hα1)
          funext s
          rw [hV s, (hsum s).tsum_eq_zero_add]
          simp only [policyOp, pow_zero, one_mul, R0]
          congr 1
          simp only [hV, RS, ← tsum_mul_left]
          rw [← Summable.tsum_finsetSum (fun i _ => (hsum i).mul_left _), ← tsum_mul_left]
          refine tsum_congr fun t => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        -- contraction of policy operator
        have hTμ : ∀ (ν : S → A) (x y : S → ℝ),
            ‖policyOp M ν x - policyOp M ν y‖ ≤ M.α * ‖x - y‖ := by
          intro ν x y
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro s
          have e : (policyOp M ν x - policyOp M ν y) s = M.α * ∑ j, M.P s (ν s) j * (x - y) j := by
            simp only [policyOp, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
            ring
          rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos hα0]
          refine mul_le_mul_of_nonneg_left ?_ hα0.le
          have hxy : ∀ j, |(x - y) j| ≤ ‖x - y‖ := fun j => norm_le_pi_norm (x - y) j
          rw [abs_le]
          constructor
          · have := havg s (ν s) (fun j => -(x - y) j) ‖x - y‖ (fun j => by
              have := (abs_le.mp (hxy j)).1; linarith)
            simp only [mul_neg, Finset.sum_neg_distrib] at this
            linarith
          · exact havg s (ν s) _ _ fun j => (abs_le.mp (hxy j)).2
        have hTμm : ∀ (ν : S → A) (n : ℕ) (x y : S → ℝ),
            ‖(policyOp M ν)^[n] x - (policyOp M ν)^[n] y‖ ≤ M.α ^ n * ‖x - y‖ := by
          intro ν n
          induction n with
          | zero => intro x y; simp
          | succ n ih =>
            intro x y
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            calc _ ≤ M.α * _ := hTμ ν _ _
              _ ≤ M.α * (M.α ^ n * ‖x - y‖) := mul_le_mul_of_nonneg_left (ih x y) hα0.le
              _ = _ := by ring
        -- contraction of Bellman operator
        have hT : ∀ (x y : S → ℝ), ‖bellmanOp M x - bellmanOp M y‖ ≤ M.α * ‖x - y‖ := by
          have key : ∀ (x y : S → ℝ) s, bellmanOp M x s ≤ bellmanOp M y s + M.α * ‖x - y‖ := by
            intro x y s
            simp only [bellmanOp, FoundationsML.ReinforcementLearning.BellmanOperator]
            refine Finset.sup'_le _ _ fun a _ => ?_
            have h1 := Finset.le_sup' (fun a : A => M.r s a + M.α * ∑ j : S, M.P s a j * y j)
              (Finset.mem_univ a)
            have h2 : ∑ j, M.P s a j * (x - y) j ≤ ‖x - y‖ :=
              havg s a _ _ fun j => (abs_le.mp (norm_le_pi_norm (x - y) j)).2
            simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at h2
            have h3 := mul_le_mul_of_nonneg_left h2 hα0.le
            linarith
          intro x y
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro s
          rw [Real.norm_eq_abs, abs_le, Pi.sub_apply]
          have h1 := key x y s
          have h2 := key y x s
          rw [norm_sub_rev y x] at h2
          constructor <;> linarith
        have hTn : ∀ (n : ℕ) (x y : S → ℝ),
            ‖(bellmanOp M)^[n] x - (bellmanOp M)^[n] y‖ ≤ M.α ^ n * ‖x - y‖ := by
          intro n
          induction n with
          | zero => intro x y; simp
          | succ n ih =>
            intro x y
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            calc _ ≤ M.α * _ := hT _ _
              _ ≤ M.α * (M.α ^ n * ‖x - y‖) := mul_le_mul_of_nonneg_left (ih x y) hα0.le
              _ = _ := by ring
        -- ranges
        let B : ℝ := 1 / (1 - M.α)
        have hB0 : 0 < B := by positivity
        have hBfix : 1 + M.α * B = B := by simp only [B]; field_simp; ring
        have hVrange : ∀ (ν : S → A) s, 0 ≤ valueOf M ν s ∧ valueOf M ν s ≤ B := by
          intro ν
          have hV : ∀ s, valueOf M ν s = M.r s (ν s) + M.α * ∑ j, M.P s (ν s) j * valueOf M ν j :=
            fun s => (congrFun (hfix ν) s).symm
          obtain ⟨smax, hmax⟩ := Finite.exists_max (valueOf M ν)
          obtain ⟨smin, hmin⟩ := Finite.exists_min (valueOf M ν)
          intro s
          constructor
          · refine le_trans ?_ (hmin s)
            have h1 := hV smin
            have h2 := havg smin (ν smin) (fun j => - valueOf M ν j) (- valueOf M ν smin)
              (fun j => neg_le_neg (hmin j))
            simp only [mul_neg, Finset.sum_neg_distrib] at h2
            have h3 := (M.r_mem smin (ν smin)).1
            have h4 : valueOf M ν smin ≤ ∑ j, M.P smin (ν smin) j * valueOf M ν j := by linarith
            have h5 := mul_le_mul_of_nonneg_left h4 hα0.le
            by_contra hneg
            push Not at hneg
            nlinarith
          · refine le_trans (hmax s) ?_
            have h1 := hV smax
            have h2 := havg smax (ν smax) _ _ hmax
            have h3 := (M.r_mem smax (ν smax)).2
            have h5 := mul_le_mul_of_nonneg_left h2 hα0.le
            simp only [B]
            rw [le_div_iff₀ h1α]
            nlinarith
        have hTrange : ∀ (x : S → ℝ), (∀ s, 0 ≤ x s ∧ x s ≤ B) →
            ∀ s, 0 ≤ bellmanOp M x s ∧ bellmanOp M x s ≤ B := by
          intro x hx s
          simp only [bellmanOp, FoundationsML.ReinforcementLearning.BellmanOperator]
          constructor
          · obtain ⟨a⟩ := ‹Nonempty A›
            have h1 := Finset.le_sup' (fun a : A => M.r s a + M.α * ∑ j : S, M.P s a j * x j)
              (Finset.mem_univ a)
            refine le_trans ?_ h1
            have h2 := havg0 s a x fun j => (hx j).1
            have h3 := (M.r_mem s a).1
            positivity
          · refine Finset.sup'_le _ _ fun a _ => ?_
            have h2 := havg s a x B fun j => (hx j).2
            have h3 := (M.r_mem s a).2
            have h4 := mul_le_mul_of_nonneg_left h2 hα0.le
            linarith
        have hTnrange : ∀ (n : ℕ) (x : S → ℝ), (∀ s, 0 ≤ x s ∧ x s ≤ B) →
            ∀ s, 0 ≤ (bellmanOp M)^[n] x s ∧ (bellmanOp M)^[n] x s ≤ B := by
          intro n
          induction n with
          | zero => intro x hx; simpa using hx
          | succ n ih =>
            intro x hx
            rw [Function.iterate_succ_apply']
            exact hTrange _ (ih x hx)
        have hdiff : ∀ x y : S → ℝ, (∀ s, 0 ≤ x s ∧ x s ≤ B) → (∀ s, 0 ≤ y s ∧ y s ≤ B) →
            ‖x - y‖ ≤ B := by
          intro x y hx hy
          rw [pi_norm_le_iff_of_nonneg hB0.le]
          intro s
          rw [Real.norm_eq_abs, abs_le, Pi.sub_apply]
          have := hx s
          have := hy s
          constructor <;> linarith
        -- operator norms
        have hopΦ : ∀ (v : Fin d → ℝ), ‖Φ.mulVec v‖ ≤ opNormInf Φ * ‖v‖ := by
          intro v
          exact Matrix.linfty_opNorm_mulVec Φ v
        have hopΦ0 : 0 ≤ opNormInf Φ := by
          let _ := (Matrix.linftyOpNormedAddCommGroup (m := S) (n := Fin d) (α := ℝ))
          exact norm_nonneg Φ
        have hopX0 : ∀ X : Matrix S S ℝ, 0 ≤ opNormInf X := by
          intro X
          let _ := (Matrix.linftyOpNormedAddCommGroup (m := S) (n := S) (α := ℝ))
          exact norm_nonneg X
        -- suprema over k are over finite sets
        have hbdd : ∀ f : Finset S → ℝ, BddAbove (Set.range fun k : ℕ => f (D k)) := by
          intro f
          refine ((Set.finite_range f).subset ?_).bddAbove
          rintro _ ⟨k, rfl⟩
          exact ⟨D k, rfl⟩
        have hFV : ∀ k, opNormInf (lsOp Φ (D k)) ≤ deltaFV Φ D := fun k =>
          le_ciSup (hbdd fun E => opNormInf (lsOp Φ E)) k
        have hFV0 : 0 ≤ deltaFV Φ D := (hopX0 _).trans (hFV 0)
        have happ : ∀ k (ν : S → A),
            ‖(lsOp Φ (D k)).mulVec (valueOf M ν) - valueOf M ν‖ ≤ deltaApp M Φ D := by
          intro k ν
          refine le_trans ?_ (le_ciSup
            (hbdd fun E => ⨆ ν : S → A, ‖(lsOp Φ E).mulVec (valueOf M ν) - valueOf M ν‖) k)
          exact le_ciSup (f := fun ν : S → A =>
            ‖(lsOp Φ (D k)).mulVec (valueOf M ν) - valueOf M ν‖) (Set.finite_range _).bddAbove ν
        have hGD : ∀ k i, |1 - γ * gramEig Φ (D k) i| ≤ alphaGD Φ D γ := by
          intro k i
          refine le_trans ?_ (le_ciSup
            (hbdd fun E => ⨆ i : Fin d, |1 - γ * gramEig Φ E i|) k)
          exact le_ciSup (f := fun i : Fin d => |1 - γ * gramEig Φ (D k) i|)
            (Set.finite_range _).bddAbove i
        have hGD0 : 0 ≤ alphaGD Φ D γ :=
          Real.iSup_nonneg fun k => Real.iSup_nonneg fun i => abs_nonneg _
        -- Euclidean norm
        have hn2 : ∀ x : Fin d → ℝ, norm2 x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
          intro x
          rw [EuclideanSpace.norm_eq]
          simp [norm2]
        -- one gradient step
        have hstep : ∀ (k : ℕ) (x : Fin d → ℝ),
            norm2 (x - γ • (gram Φ (D k)).mulVec x) ≤ alphaGD Φ D γ * norm2 x := by
          intro k x
          set hG := gram_isHermitian Φ (D k) with hGdef
          set b := hG.eigenvectorBasis with hb
          rw [hn2, hn2]
          have hcoef : ∀ i, inner ℝ (b i) (WithLp.toLp 2 (x - γ • (gram Φ (D k)).mulVec x) :
              EuclideanSpace ℝ (Fin d)) =
              (1 - γ * gramEig Φ (D k) i) * inner ℝ (b i) (WithLp.toLp 2 x) := by
            intro i
            have hev : (gram Φ (D k)).mulVec (b i).ofLp = gramEig Φ (D k) i • (b i).ofLp :=
              hG.mulVec_eigenvectorBasis i
            have hsym : (gram Φ (D k)).transpose = gram Φ (D k) := by
              simp [gram, Matrix.transpose_mul]
            simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
            rw [sub_dotProduct, smul_dotProduct]
            have : (gram Φ (D k)).mulVec x ⬝ᵥ (b i).ofLp = gramEig Φ (D k) i * (x ⬝ᵥ (b i).ofLp) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hev,
                smul_dotProduct, dotProduct_comm, smul_eq_mul]
            rw [this, smul_eq_mul]
            ring
          refine le_of_sq_le_sq ?_ (mul_nonneg hGD0 (norm_nonneg _))
          rw [mul_pow, ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hcoef, norm_mul, mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact pow_le_pow_left₀ (norm_nonneg _) (hGD k i) 2
        -- the iteration
        obtain ⟨hrank, hε, hw⟩ := hA1
        obtain ⟨hJ0, hrun⟩ := hrun
        have hJΦ : ∀ k, J k = Φ.mulVec (θ k) := by
          intro k
          cases k with
          | zero => exact hJ0
          | succ k => exact (hrun k).2.2
        obtain ⟨-, hθ, hJs⟩ := hrun k
        set Jhat : S → ℝ := noisyReturn M m H (J k) (μ (k + 1)) (w (k + 1)) with hJhat
        let θt : Fin d → ℝ := (gram Φ (D k))⁻¹.mulVec
          ((featuresOn Φ (D k)).transpose.mulVec ((restrictTo (D k)).mulVec Jhat))
        have hΦθt : Φ.mulVec θt = (lsOp Φ (D k)).mulVec Jhat := by
          simp only [θt, lsOp, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        have hunit : IsUnit (gram Φ (D k)).det := isUnit_iff_ne_zero.mpr (hrank k)
        have hGθt : (gram Φ (D k)).mulVec θt =
            (featuresOn Φ (D k)).transpose.mulVec ((restrictTo (D k)).mulVec Jhat) := by
          simp only [θt]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
        have hgd : ∀ x, gdStep Φ (D k) γ Jhat x - θt =
            (x - θt) - γ • (gram Φ (D k)).mulVec (x - θt) := by
          intro x
          rw [Matrix.mulVec_sub, hGθt, gdStep, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
          simp only [gram]
          abel
        have hiter : ∀ (n : ℕ) (x : Fin d → ℝ), norm2 ((gdStep Φ (D k) γ Jhat)^[n] x - θt) ≤
            alphaGD Φ D γ ^ n * norm2 (x - θt) := by
          intro n x
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Function.iterate_succ_apply', hgd]
            calc _ ≤ alphaGD Φ D γ * _ := hstep k _
              _ ≤ alphaGD Φ D γ * (alphaGD Φ D γ ^ n * norm2 (x - θt)) :=
                mul_le_mul_of_nonneg_left ih hGD0
              _ = _ := by ring
        have hθbound : norm2 (θ (k+1) - θt) ≤ alphaGD Φ D γ ^ η * norm2 (θ k - θt) := by
          rw [hθ]; exact hiter η (θ k)
        -- injectivity of Φ
        have hinj : ∀ x : Fin d → ℝ, Φ.mulVec x = 0 → x = 0 := by
          intro x hx
          have h1 : (featuresOn Φ (D k)).mulVec x = 0 := by
            funext i
            exact congrFun hx i
          have h2 : (gram Φ (D k)).mulVec x = 0 := by
            rw [gram, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
          have h3 := congrArg (gram Φ (D k))⁻¹.mulVec h2
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
            Matrix.mulVec_zero] at h3
        -- smallest singular value
        have hdot : ∀ (v : Fin d → ℝ), v ⬝ᵥ v = ∑ i, v i ^ 2 := by
          intro v
          simp [dotProduct, sq]
        have hdotS : ∀ (v : S → ℝ), v ⬝ᵥ v = ∑ i, v i ^ 2 := by
          intro v
          simp [dotProduct, sq]
        have hσlb : ∀ x : Fin d → ℝ, sigmaMin Φ * norm2 x ≤ Real.sqrt (∑ i, (Φ.mulVec x) i ^ 2) := by
          intro x
          by_cases hx : norm2 x = 0
          · rw [hx, mul_zero]; exact Real.sqrt_nonneg _
          have hxpos : 0 < norm2 x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hx)
          have hsq : norm2 x ^ 2 = ∑ i, x i ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
          have hunitx : ((norm2 x)⁻¹ • x) ⬝ᵥ ((norm2 x)⁻¹ • x) = 1 := by
            rw [hdot]
            simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
            rw [← Finset.mul_sum, ← hsq]
            field_simp
          have h1 : sigmaMin Φ ≤ Real.sqrt ((Φ.mulVec ((norm2 x)⁻¹ • x)) ⬝ᵥ
              (Φ.mulVec ((norm2 x)⁻¹ • x))) := by
            refine ciInf_le (f := fun x : {x : Fin d → ℝ // x ⬝ᵥ x = 1} =>
              Real.sqrt ((Φ.mulVec x.1) ⬝ᵥ (Φ.mulVec x.1))) ?_ ⟨_, hunitx⟩
            refine ⟨0, ?_⟩
            rintro _ ⟨y, rfl⟩
            exact Real.sqrt_nonneg _
          have h2 : Real.sqrt ((Φ.mulVec ((norm2 x)⁻¹ • x)) ⬝ᵥ (Φ.mulVec ((norm2 x)⁻¹ • x))) =
              (norm2 x)⁻¹ * Real.sqrt (∑ i, (Φ.mulVec x) i ^ 2) := by
            rw [hdotS, Matrix.mulVec_smul]
            simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
            rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          rw [h2] at h1
          calc sigmaMin Φ * norm2 x ≤ ((norm2 x)⁻¹ * Real.sqrt (∑ i, (Φ.mulVec x) i ^ 2)) * norm2 x :=
                mul_le_mul_of_nonneg_right h1 hxpos.le
            _ = _ := by field_simp
        have hσpos : 0 < d → 0 < sigmaMin Φ := by
          intro hd
          let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ S := Matrix.toEuclideanLin Φ
          have hker : LinearMap.ker f = ⊥ := by
            rw [LinearMap.ker_eq_bot']
            intro x hx
            have : Φ.mulVec x.ofLp = 0 := by
              have := congrArg WithLp.ofLp hx
              simpa [f] using this
            have := hinj _ this
            ext i
            exact congrFun this i
          obtain ⟨K, hK, hanti⟩ := f.exists_antilipschitzWith hker
          have hK' : (0:ℝ) < K := hK
          have hne : Nonempty {x : Fin d → ℝ // x ⬝ᵥ x = 1} :=
            ⟨⟨Pi.single ⟨0, hd⟩ 1, by simp⟩⟩
          refine lt_of_lt_of_le (inv_pos.mpr hK') ?_
          refine le_ciInf fun x => ?_
          have h1 := hanti.le_mul_dist (WithLp.toLp 2 x.1) 0
          rw [map_zero, dist_zero_right, dist_zero_right, ← hn2, EuclideanSpace.norm_eq] at h1
          have h2 : norm2 x.1 = 1 := by
            rw [norm2, ← hdot, x.2, Real.sqrt_one]
          have h3 : Real.sqrt (∑ i, ‖(f (WithLp.toLp 2 x.1)).ofLp i‖ ^ 2) =
              Real.sqrt ((Φ.mulVec x.1) ⬝ᵥ (Φ.mulVec x.1)) := by
            rw [hdotS]
            simp [f]
          rw [h2, h3] at h1
          rw [inv_le_iff_one_le_mul₀ hK', mul_comm]
          exact h1
        have hsup : ∀ x : Fin d → ℝ, ‖x‖ ≤ norm2 x := by
          intro x
          rw [pi_norm_le_iff_of_nonneg (show 0 ≤ norm2 x from Real.sqrt_nonneg _)]
          intro i
          rw [Real.norm_eq_abs]
          refine Real.abs_le_sqrt ?_
          exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _)
            (Finset.mem_univ i)
        have h2sup : ∀ y : S → ℝ, Real.sqrt (∑ i, y i ^ 2) ≤ Real.sqrt (Fintype.card S) * ‖y‖ := by
          intro y
          rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_mul (Nat.cast_nonneg _)]
          refine Real.sqrt_le_sqrt ?_
          calc ∑ i, y i ^ 2 ≤ ∑ _i : S, ‖y‖ ^ 2 := Finset.sum_le_sum fun i _ => by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm y i) 2
            _ = _ := by simp
        have hgap : ‖J (k+1) - Φ.mulVec θt‖ ≤
            gdFactor Φ * alphaGD Φ D γ ^ η * ‖J k - Φ.mulVec θt‖ := by
          rw [hJΦ (k+1), hJΦ k, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub]
          rcases Nat.eq_zero_or_pos d with hd | hd
          · subst hd
            have e1 : θ (k+1) - θt = 0 := Subsingleton.elim _ _
            have e2 : θ k - θt = 0 := Subsingleton.elim _ _
            rw [e1, e2, Matrix.mulVec_zero]
            simp
          · have hσ := hσpos hd
            have h1 : norm2 (θ k - θt) ≤ Real.sqrt (Fintype.card S) *
                ‖Φ.mulVec (θ k - θt)‖ / sigmaMin Φ := by
              rw [le_div_iff₀ hσ, mul_comm]
              exact (hσlb _).trans (h2sup _)
            calc ‖Φ.mulVec (θ (k+1) - θt)‖ ≤ opNormInf Φ * ‖θ (k+1) - θt‖ := hopΦ _
              _ ≤ opNormInf Φ * (alphaGD Φ D γ ^ η * (Real.sqrt (Fintype.card S) *
                ‖Φ.mulVec (θ k - θt)‖ / sigmaMin Φ)) := by
                  refine mul_le_mul_of_nonneg_left ?_ hopΦ0
                  refine (hsup _).trans (hθbound.trans ?_)
                  exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hGD0 _)
              _ = _ := by rw [gdFactor]; ring
        have hgF0 : 0 ≤ gdFactor Φ * alphaGD Φ D γ ^ η := by
          refine mul_nonneg ?_ (pow_nonneg hGD0 _)
          refine div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hopΦ0) ?_
          exact Real.iInf_nonneg fun x => Real.sqrt_nonneg _
        -- the least squares part
        set e : ℝ := ‖J k - valueOf M (μ k)‖ with he
        have he0 : 0 ≤ e := norm_nonneg _
        have hret : ‖(bellmanOp M)^[H-1] (J k) - valueOf M (μ (k+1))‖ ≤ M.α ^ (H-1) * e + B := by
          calc _ ≤ ‖(bellmanOp M)^[H-1] (J k) - (bellmanOp M)^[H-1] (valueOf M (μ k))‖ +
                ‖(bellmanOp M)^[H-1] (valueOf M (μ k)) - valueOf M (μ (k+1))‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ _ := add_le_add (hTn _ _ _)
                (hdiff _ _ (hTnrange _ _ (hVrange _)) (hVrange _))
        have hfixm : ∀ n : ℕ, (policyOp M (μ (k+1)))^[n] (valueOf M (μ (k+1))) =
            valueOf M (μ (k+1)) := fun n => Function.iterate_fixed (hfix _) n
        have hJhatd : ‖Jhat - valueOf M (μ (k+1))‖ ≤ M.α ^ m * (M.α ^ (H-1) * e + B) + εPE := by
          have e1 : Jhat - valueOf M (μ (k+1)) =
              ((policyOp M (μ (k+1)))^[m] ((bellmanOp M)^[H-1] (J k)) -
                (policyOp M (μ (k+1)))^[m] (valueOf M (μ (k+1)))) + w (k+1) := by
            rw [hfixm]
            funext s
            simp only [hJhat, noisyReturn, Pi.add_apply, Pi.sub_apply]
            ring
          rw [e1]
          refine (norm_add_le _ _).trans (add_le_add ?_ (hw _))
          exact (hTμm _ _ _ _).trans (mul_le_mul_of_nonneg_left hret (pow_nonneg hα0.le _))
        have hLS : ‖Φ.mulVec θt - valueOf M (μ (k+1))‖ ≤
            betaLS M Φ D m H * e + tauLS M Φ D m H εPE := by
          rw [hΦθt]
          have e1 : (lsOp Φ (D k)).mulVec Jhat - valueOf M (μ (k+1)) =
              (lsOp Φ (D k)).mulVec (Jhat - valueOf M (μ (k+1))) +
              ((lsOp Φ (D k)).mulVec (valueOf M (μ (k+1))) - valueOf M (μ (k+1))) := by
            rw [Matrix.mulVec_sub]; abel
          rw [e1]
          have h1 : ‖(lsOp Φ (D k)).mulVec (Jhat - valueOf M (μ (k+1)))‖ ≤
              deltaFV Φ D * (M.α ^ m * (M.α ^ (H-1) * e + B) + εPE) :=
            (Matrix.linfty_opNorm_mulVec _ _).trans
              (mul_le_mul (hFV k) hJhatd (norm_nonneg _) hFV0)
          have h2 := happ k (μ (k+1))
          have hpow : M.α ^ (m + H - 1) = M.α ^ m * M.α ^ (H - 1) := by
            rw [← pow_add]; congr 1; omega
          have h3 : 0 ≤ deltaFV Φ D * (M.α ^ (m + H - 1) * B) := by positivity
          refine (norm_add_le _ _).trans ?_
          have e2 : betaLS M Φ D m H * e + tauLS M Φ D m H εPE =
              deltaFV Φ D * (M.α ^ m * (M.α ^ (H-1) * e + B) + εPE) + deltaApp M Φ D +
              deltaFV Φ D * (M.α ^ (m + H - 1) * B) := by
            simp only [betaLS, tauLS, B]
            rw [hpow]
            ring
          linarith
        -- assembling
        have hJt : ‖J k - Φ.mulVec θt‖ ≤ e + B + (betaLS M Φ D m H * e + tauLS M Φ D m H εPE) := by
          have h1 : ‖J k - valueOf M (μ (k+1))‖ ≤ e + B :=
            (norm_sub_le_norm_sub_add_norm_sub _ (valueOf M (μ k)) _).trans
              (add_le_add le_rfl (hdiff _ _ (hVrange _) (hVrange _)))
          have h2 := norm_sub_le_norm_sub_add_norm_sub (J k) (valueOf M (μ (k+1))) (Φ.mulVec θt)
          rw [norm_sub_rev (valueOf M (μ (k+1)))] at h2
          linarith
        have hfinal := norm_sub_le_norm_sub_add_norm_sub (valueOf M (μ (k+1))) (Φ.mulVec θt) (J (k+1))
        rw [norm_sub_rev (valueOf M (μ (k+1))) (Φ.mulVec θt), norm_sub_rev (Φ.mulVec θt) (J (k+1))] at hfinal
        have hg2 := hgap.trans (mul_le_mul_of_nonneg_left hJt hgF0)
        have hB' : Real.sqrt (Fintype.card S) * opNormInf Φ / ((1 - M.α) * sigmaMin Φ) *
            alphaGD Φ D γ ^ η = gdFactor Φ * alphaGD Φ D γ ^ η * B := by
          simp only [gdFactor, B, div_eq_mul_inv, mul_inv]
          ring
        rw [betaGD, tauGD, hB']
        refine (hfinal.trans (add_le_add hLS hg2)).trans (le_of_eq ?_)
        ring
