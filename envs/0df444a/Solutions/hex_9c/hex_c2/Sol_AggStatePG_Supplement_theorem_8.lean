-- Prove2me | solution 1 for AggStatePG.Supplement.theorem_8
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:28:31.69804+00:00
-- url     : https://prove2.me/submissions/953ad931-d042-4de2-8238-37147a60a215

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_d0.hex_41.Def_PolicyGradTheory_ProjGA_MDP
import Definitions.hex_82.hex_d2.Def_PolicyGradTheory_ProjGA_Algorithm
import Definitions.hex_ca.hex_e1.Def_AggStatePG_Jext
import Definitions.hex_e1.hex_20.Def_AggStatePG_aggSet
import Definitions.hex_f5.hex_66.Def_AggStatePG_Supplement_IsFWPGRun
import Definitions.hex_7e.hex_4e.Def_AggStatePG_Supplement_IsSoftAPIRun

open FoundationsML.ReinforcementLearning PolicyGradTheory.ProjGA

open AggStatePG
open AggStatePG.Supplement

/-- **Theorem 8** (Russo, *Approximation Benefits of Policy Gradient Methods with Aggregated
States*, arXiv:2007.11684v3, Theorem 8, p.16). Suppose Algorithms 3 and 4 are applied with the same
inputs and the optimization problems in step (2) of Algorithm 3 and step (3) of Algorithm 4 always
have unique solutions. Then each algorithm produces an identical sequence of policies.

**Formalization Note.**
* The MDP (p.4): finite `S`, `A`; `P` a transition kernel; real rewards `r`; `γ ∈ (0,1)`; `ρ` a
  distribution. The common inputs are `α`, `π_1 = x₁ ∈ Π` (`simplexSet`, not necessarily in `Π_φ`)
  and `φ : S → ι`.
* The step size `α` is not specified on p.17; it is read as `α ∈ [0,1]`, so that the soft update is
  a convex combination and every iterate is a policy (where `∇J`, `Q_π` and `η_π` are the paper's
  objects).
* `x, x̃` is any run of Algorithm 3 (`IsFWPGRun`) and `y, ỹ, Q̂` any run of Algorithm 4
  (`IsSoftAPIRun`), both from these inputs.
* Uniqueness in step (2) of Algorithm 3 (`huniq3`): at every `t ≥ 1`, every maximizer over `Π_φ` of
  `π ↦ ⟨∇J(x t), π − x t⟩` equals `x̃ (t+1)`. Uniqueness in step (3) of Algorithm 4 (`huniq4`): at
  every `t ≥ 1` and every state `s`, `argmax_a Q̂_t(s, a)` has at most one element. Uniqueness of
  Algorithm 4's least-squares step (2) is not assumed (the page does not assume it).
* "Identical sequence of policies": `x t = y t` for every `t ≥ 1`. -/
theorem solution {S A ι : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (r : S → A → ℝ)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (ρ : S → ℝ) (hρ : IsDist ρ) (φ : S → ι)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x₁ : EuclideanSpace ℝ (S × A)) (hx₁ : x₁ ∈ simplexSet S A)
    (x xt y yt : ℕ → EuclideanSpace ℝ (S × A)) (Qhat : ℕ → S → A → ℝ)
    (hFW : IsFWPGRun P r γ ρ φ α x₁ x xt)
    (hSAPI : IsSoftAPIRun P r γ ρ φ α x₁ y yt Qhat)
    (huniq3 : ∀ t : ℕ, 1 ≤ t → ∀ z ∈ (AggStatePG.aggSet φ : Set (EuclideanSpace ℝ (S × A))),
      (∀ z' ∈ (AggStatePG.aggSet φ : Set (EuclideanSpace ℝ (S × A))),
        inner ℝ (gradient (AggStatePG.Jext P r γ ρ) (x t)) (z' - x t) ≤
          inner ℝ (gradient (AggStatePG.Jext P r γ ρ) (x t)) (z - x t)) →
      z = xt (t + 1))
    (huniq4 : ∀ t : ℕ, 1 ≤ t → ∀ (s : S) (a b : A),
      (∀ c : A, Qhat t s c ≤ Qhat t s a) → (∀ c : A, Qhat t s c ≤ Qhat t s b) → a = b) :
    ∀ t : ℕ, 1 ≤ t → x t = y t := by
      classical
      have PG : ∀ x0 ∈ simplexSet S A, ∀ v : EuclideanSpace ℝ (S × A),
          inner ℝ (gradient (AggStatePG.Jext P r γ ρ) x0) v =
          ∑ s, ∑ a, visitation (asPolicy x0) P γ ρ s * QFunction (asPolicy x0) P r γ s a * v (s,a) := by
        intro x0 hx0 v
        open Filter Topology Asymptotics Matrix in
        (
          letI : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
          letI : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
          haveI : CompleteSpace (Matrix S S ℝ) := by infer_instance
          let M : EuclideanSpace ℝ (S × A) → Matrix S S ℝ := fun x => Matrix.of fun s s' => ∑ a, x (s,a) * P s a s'
          let R : EuclideanSpace ℝ (S × A) → S → ℝ := fun x s => ∑ a, x (s,a) * r s a
          let N : EuclideanSpace ℝ (S × A) → Matrix S S ℝ := fun x => ∑' n, (γ • M x)^n
          have hOcc : ∀ x n s0 s', OccupationDist (asPolicy x) P s0 n s' = (M x ^ n) s0 s' := by
            intro x n
            induction n with
            | zero => intro s0 s'; simp [OccupationDist, Matrix.one_apply, eq_comm]
            | succ n ih =>
              intro s0 s'
              rw [pow_succ, Matrix.mul_apply]
              simp only [OccupationDist, ih]
              rfl
          have hcont : Continuous (fun x => γ • M x) := by
            have hMc : Continuous M := by
              apply continuous_pi; intro s; apply continuous_pi; intro s'
              simp only [M, Matrix.of_apply]
              fun_prop
            exact hMc.const_smul γ
          have hM0 : ‖M x0‖ ≤ 1 := by
            rw [Matrix.linfty_opNorm_def]
            have : (Finset.univ.sup fun i : S => ∑ j : S, ‖M x0 i j‖₊) ≤ 1 := by
              apply Finset.sup_le; intro s _
              rw [← NNReal.coe_le_coe]; push_cast
              have h1 : ∀ s', ‖M x0 s s'‖ = M x0 s s' := fun s' => by
                rw [Real.norm_eq_abs, abs_of_nonneg]
                exact Finset.sum_nonneg fun a _ => mul_nonneg ((hx0 s).1 a) ((hP s a).1 s')
              simp only [h1]
              simp only [M, Matrix.of_apply]
              rw [Finset.sum_comm]
              simp only [← Finset.mul_sum, (hP s _).2, mul_one]
              exact le_of_eq ((hx0 s).2)
            exact_mod_cast this
          have hnorm0 : ‖γ • M x0‖ < 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ0]
            nlinarith [norm_nonneg (M x0)]
          have hev : ∀ᶠ x in 𝓝 x0, ‖γ • M x‖ < 1 :=
            hcont.continuousAt.norm.eventually (gt_mem_nhds hnorm0)
          have hV : ∀ x, ‖γ • M x‖ < 1 → ∀ s, PolicyValue (asPolicy x) P r γ s = (N x *ᵥ R x) s := by
            intro x hx s
            have hS : Summable (fun n => (γ • M x)^n) := summable_geometric_of_norm_lt_one hx
            have hS2 : ∀ s', Summable (fun n => ((γ • M x)^n) s s') := fun s' =>
              Pi.summable.mp (Pi.summable.mp hS s) s'
            simp only [PolicyValue, Matrix.mulVec, dotProduct, N]
            have e1 : ∀ s', (∑' n, (γ • M x)^n) s s' = ∑' n, ((γ • M x)^n) s s' := fun s' => by
              have h1 : (∑' n, (γ • M x)^n) s = ∑' n, ((γ • M x)^n) s := tsum_apply hS
              rw [h1]; exact tsum_apply (Pi.summable.mp hS s)
            simp only [e1]
            simp only [← tsum_mul_right]
            rw [← Summable.tsum_finsetSum (fun s' _ => (hS2 s').mul_right _)]
            congr 1; ext n
            rw [Finset.mul_sum]
            congr 1; ext s'
            simp only [hOcc, smul_pow, Matrix.smul_apply, smul_eq_mul, InducedReward, asPolicy, R]
            ring
          have hvis : ∀ s, visitation (asPolicy x0) P γ ρ s = (1-γ) * (vecMul ρ (N x0)) s := by
            intro s
            have hS : Summable (fun n => (γ • M x0)^n) := summable_geometric_of_norm_lt_one hnorm0
            have e1 : ∀ s0, (∑' n, (γ • M x0)^n) s0 s = ∑' n, ((γ • M x0)^n) s0 s := fun s0 => by
              have h1 : (∑' n, (γ • M x0)^n) s0 = ∑' n, ((γ • M x0)^n) s0 := tsum_apply hS
              rw [h1]; exact tsum_apply (Pi.summable.mp hS s0)
            have hS2 : ∀ s0, Summable (fun n => ((γ • M x0)^n) s0 s) := fun s0 =>
              Pi.summable.mp (Pi.summable.mp hS s0) s
            simp only [visitation, vecMul, dotProduct, N, e1]
            congr 1
            simp only [← tsum_mul_left]
            rw [← Summable.tsum_finsetSum (fun s0 _ => (hS2 s0).mul_left _)]
            congr 1; ext n
            rw [Finset.mul_sum]
            congr 1; ext s0
            simp only [hOcc, smul_pow, Matrix.smul_apply, smul_eq_mul]
            ring
          have hNeq : ∀ x, (hx : ‖γ • M x‖ < 1) → N x = Ring.inverse (1 - γ • M x) := by
            intro x hx
            exact geom_series_eq_inverse _ hx
          have hNcont : ContinuousAt N x0 := by
            have h1 : ContinuousAt (fun x => Ring.inverse (1 - γ • M x)) x0 := by
              apply ContinuousAt.comp_of_eq (NormedRing.inverse_continuousAt (Units.oneSub _ hnorm0))
              · exact (continuous_const.sub hcont).continuousAt
              · simp
            apply h1.congr
            filter_upwards [hev] with x hx
            exact (hNeq x hx).symm
          set Q0 : S → A → ℝ := QFunction (asPolicy x0) P r γ with hQ0def
          set V0 : S → ℝ := N x0 *ᵥ R x0 with hV0def
          have hJ : ∀ x, ‖γ • M x‖ < 1 → AggStatePG.Jext P r γ ρ x = (1-γ) * (ρ ⬝ᵥ (N x *ᵥ R x)) := by
            intro x hx
            simp only [AggStatePG.Jext, directValue, valueAt, hV x hx, dotProduct]
          have hQ0 : ∀ s a, Q0 s a = r s a + γ * ∑ s', P s a s' * V0 s' := by
            intro s a
            simp only [hQ0def, QFunction, hV x0 hnorm0, hV0def]
          have hB0 : (1 - γ • M x0) * N x0 = 1 := mul_neg_geom_series _ hnorm0
          have hV0 : ∀ s, V0 s = R x0 s + ((γ • M x0) *ᵥ V0) s := by
            have h1 : (1 - γ • M x0) *ᵥ V0 = R x0 := by
              rw [hV0def, Matrix.mulVec_mulVec, hB0, Matrix.one_mulVec]
            intro s
            have h2 := congrFun h1 s
            rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h2
            simp only [Pi.sub_apply] at h2
            linarith
          have hkey : ∀ x, ‖γ • M x‖ < 1 → AggStatePG.Jext P r γ ρ x - AggStatePG.Jext P r γ ρ x0 =
              (1-γ) * ∑ s, (ρ ᵥ* N x) s * ∑ a, (x (s,a) - x0 (s,a)) * Q0 s a := by
            intro x hx
            have hBx : N x * (1 - γ • M x) = 1 := geom_series_mul_neg _ hx
            have hdiff : N x *ᵥ R x - V0 = N x *ᵥ (R x + (γ • M x) *ᵥ V0 - V0) := by
              rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec]
              have : V0 = N x *ᵥ V0 - (N x * (γ • M x)) *ᵥ V0 := by
                rw [← Matrix.sub_mulVec, ← mul_one (N x), mul_assoc, one_mul, ← mul_sub, hBx, Matrix.one_mulVec]
              nth_rw 1 [this]; abel
            have hw : ∀ s, (R x + (γ • M x) *ᵥ V0 - V0) s = ∑ a, (x (s,a) - x0 (s,a)) * Q0 s a := by
              intro s
              simp only [Pi.add_apply, Pi.sub_apply]
              rw [hV0 s]
              simp only [hQ0, R, M, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
              simp only [Finset.sum_mul, Finset.mul_sum, mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
              rw [Finset.sum_comm (f := fun a s' => (x (s,a)) * (γ * (P s a s' * V0 s')))]
              rw [Finset.sum_comm (f := fun a s' => (x0 (s,a)) * (γ * (P s a s' * V0 s')))]
              have e : ∀ (y : EuclideanSpace ℝ (S × A)), ∑ y_1, ∑ x_1, γ * (y.ofLp (s, x_1) * P s x_1 y_1) * V0 y_1 = ∑ y_1, ∑ x_1, y.ofLp (s, x_1) * (γ * (P s x_1 y_1 * V0 y_1)) := by
                intro y; congr 1; ext; congr 1; ext; ring
              rw [e x, e x0]; ring
            rw [hJ x hx, hJ x0 hnorm0, ← mul_sub, ← dotProduct_sub, hdiff, Matrix.dotProduct_mulVec]
            simp only [dotProduct, hw]
          let φ : EuclideanSpace ℝ (S × A) →L[ℝ] ℝ :=
            ∑ p : S × A, ((1-γ) * (vecMul ρ (N x0)) p.1 * Q0 p.1 p.2) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : S × A => ℝ) p)
          have hφ : ∀ h : EuclideanSpace ℝ (S × A), φ h = ∑ s, ∑ a, (1-γ) * (vecMul ρ (N x0)) s * Q0 s a * h (s,a) := by
            intro h
            simp only [φ, _root_.sum_apply, _root_.smul_apply, PiLp.proj_apply, smul_eq_mul]
            rw [Fintype.sum_prod_type]
          have hF : HasFDerivAt (AggStatePG.Jext P r γ ρ) φ x0 := by
            apply HasFDerivAt.of_isLittleO
            have heq : (fun x' => AggStatePG.Jext P r γ ρ x' - AggStatePG.Jext P r γ ρ x0 - φ (x' - x0)) =ᶠ[𝓝 x0]
                (fun x' => ∑ s, (1-γ) * (((vecMul ρ (N x')) s - (vecMul ρ (N x0)) s) * ∑ a, (x' (s,a) - x0 (s,a)) * Q0 s a)) := by
              filter_upwards [hev] with x' hx'
              rw [hkey x' hx', hφ, Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro s _
              rw [show ∑ a, (1-γ) * (vecMul ρ (N x0)) s * Q0 s a * (x' - x0) (s,a)
                  = (1-γ) * (vecMul ρ (N x0)) s * ∑ a, (x' (s,a) - x0 (s,a)) * Q0 s a by
                rw [Finset.mul_sum]; congr 1; ext a; simp only [PiLp.sub_apply]; ring]
              ring
            refine IsLittleO.congr' ?_ heq.symm EventuallyEq.rfl
            rw [← isLittleO_norm_right]
            apply IsLittleO.fun_sum; intro s _
            apply IsLittleO.const_mul_left
            have hu : (fun x' => (vecMul ρ (N x')) s - (vecMul ρ (N x0)) s) =o[𝓝 x0] (fun _ => (1:ℝ)) := by
              rw [isLittleO_one_iff]
              have hc : ∀ s0, ContinuousAt (fun x' => N x' s0 s) x0 := fun s0 => by
                have hcA : Continuous (fun B : Matrix S S ℝ => B s0 s) :=
                  (continuous_apply s).comp (continuous_apply s0)
                exact hcA.continuousAt.comp hNcont
              have ht : Tendsto (fun x' => ∑ s0, ρ s0 * N x' s0 s) (𝓝 x0) (𝓝 (∑ s0, ρ s0 * N x0 s0 s)) :=
                tendsto_finsetSum _ (fun s0 _ => (hc s0).tendsto.const_mul (ρ s0))
              have ht2 := ht.sub_const (∑ s0, ρ s0 * N x0 s0 s)
              simp only [sub_self] at ht2
              simpa [vecMul, dotProduct] using ht2
            have hw : (fun x' => ∑ a, (x' (s,a) - x0 (s,a)) * Q0 s a) =O[𝓝 x0] (fun x' => ‖x' - x0‖) := by
              apply IsBigO.of_bound (∑ a, |Q0 s a|)
              filter_upwards with x'
              rw [Real.norm_eq_abs, norm_norm, Finset.sum_mul]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
              rw [abs_mul, mul_comm]
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              have := PiLp.norm_apply_le (x' - x0) (s,a)
              simpa [Real.norm_eq_abs] using this
            simpa using hu.mul_isBigO hw
          have hgrad : gradient (AggStatePG.Jext P r γ ρ) x0 = (InnerProductSpace.toDual ℝ _).symm φ := by
            unfold gradient; rw [hF.fderiv]
          rw [hgrad, InnerProductSpace.toDual_symm_apply, hφ]
          simp only [hvis]
        )
      obtain ⟨hx1, hFWs⟩ := hFW
      obtain ⟨hy1, hSs⟩ := hSAPI
      have hsimp : ∀ t, 1 ≤ t → x t ∈ simplexSet S A := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => rw [hx1]; exact hx₁
        | succ n hn ih =>
          obtain ⟨⟨hmem, _⟩, hstep⟩ := hFWs n hn
          rw [hstep]
          intro s
          have h1 := hmem.1 s
          have h2 := ih s
          simp only [asPolicy] at h1 h2 ⊢
          constructor
          · intro a
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have := h1.1 a; have := h2.1 a
            have : 0 ≤ 1 - α := by linarith
            positivity
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h1.2, h2.2]
            ring
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => rw [hx1, hy1]
      | succ n hn ih =>
        obtain ⟨⟨hxtmem, hxtmax⟩, hxstep⟩ := hFWs n hn
        obtain ⟨hfit, hgreedy, hystep⟩ := hSs n hn
        have hxn := hsimp n hn
        have hyn : y n ∈ simplexSet S A := ih ▸ hxn
        choose amax hamax hind using hgreedy
        have hind' : ∀ s b, yt (n+1) (s,b) = if b = amax s then 1 else 0 := hind
        have hQagg := hfit.1
        have hyt_agg : yt (n+1) ∈ (AggStatePG.aggSet φ : Set (EuclideanSpace ℝ (S × A))) := by
          refine ⟨?_, ?_⟩
          · intro s
            refine ⟨fun a => ?_, ?_⟩
            · show 0 ≤ yt (n+1) (s,a)
              rw [hind']; split_ifs <;> norm_num
            · show ∑ a, yt (n+1) (s,a) = 1
              simp only [hind', Finset.sum_ite_eq', Finset.mem_univ, if_true]
          · intro s s' hss a
            have he : amax s = amax s' := by
              apply huniq4 n hn s (amax s) (amax s') (hamax s)
              intro c
              rw [hQagg c s s' hss, hQagg (amax s') s s' hss]
              exact hamax s' c
            rw [hind', hind', he]
        have hOccnn : ∀ k s0 s', 0 ≤ OccupationDist (asPolicy (y n)) P s0 k s' := by
          intro k
          induction k with
          | zero => intro s0 s'; simp only [OccupationDist]; split_ifs <;> norm_num
          | succ k ihk =>
            intro s0 s'
            simp only [OccupationDist]
            apply Finset.sum_nonneg; intro s1 _
            apply mul_nonneg (ihk s0 s1)
            simp only [InducedTransition]
            exact Finset.sum_nonneg fun a _ => mul_nonneg ((hyn s1).1 a) ((hP s1 a).1 s')
        set w := visitation (asPolicy (y n)) P γ ρ with hwdef
        set Qf := QFunction (asPolicy (y n)) P r γ with hQfdef
        have hw0 : ∀ s, 0 ≤ w s := by
          intro s
          simp only [hwdef, visitation]
          apply mul_nonneg (by linarith)
          apply tsum_nonneg; intro k
          apply mul_nonneg (pow_nonneg hγ0.le _)
          exact Finset.sum_nonneg fun s0 _ => mul_nonneg (hρ.1 s0) (hOccnn k s0 s)
        have hyt_max : ∀ z' ∈ (AggStatePG.aggSet φ : Set (EuclideanSpace ℝ (S × A))),
            inner ℝ (gradient (AggStatePG.Jext P r γ ρ) (x n)) (z' - x n) ≤
              inner ℝ (gradient (AggStatePG.Jext P r γ ρ) (x n)) (yt (n + 1) - x n) := by
          intro z' hz'
          rw [ih, PG _ hyn, PG _ hyn]
          set D : S → A → ℝ := fun s a => z' (s,a) - yt (n+1) (s,a) with hDdef
          have hDagg : D ∈ (aggQSet φ : Set (S → A → ℝ)) := by
            intro a s s' hss
            simp only [hDdef]
            rw [hz'.2 s s' hss a, hyt_agg.2 s s' hss a]
          set b := ∑ s, ∑ a, w s * (Qhat n s a - Qf s a) * D s a with hb
          set c := ∑ s, ∑ a, w s * D s a * D s a with hc
          have hc0 : 0 ≤ c := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => by
            have := hw0 s
            have : 0 ≤ D s a * D s a := mul_self_nonneg _
            rw [mul_assoc]; positivity
          have hexp : ∀ ε : ℝ, AggStatePG.wInner w ((fun s a => Qhat n s a + ε * D s a) - Qf)
              ((fun s a => Qhat n s a + ε * D s a) - Qf) =
              AggStatePG.wInner w (Qhat n - Qf) (Qhat n - Qf) + 2 * ε * b + ε^2 * c := by
            intro ε
            simp only [AggStatePG.wInner, Pi.sub_apply, hb, hc, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro s _
            apply Finset.sum_congr rfl; intro a _
            ring
          have hineq : ∀ ε : ℝ, 0 ≤ 2 * ε * b + ε^2 * c := by
            intro ε
            have hQ' : (fun s a => Qhat n s a + ε * D s a) ∈ (aggQSet φ : Set (S → A → ℝ)) := by
              intro a s s' hss
              simp only
              rw [hQagg a s s' hss, hDagg a s s' hss]
            have := hfit.2 _ hQ'
            rw [hexp] at this
            linarith
          have hb0 : b = 0 := by
            have h1 := hineq (-b / (c+1))
            have hc1 : 0 < c + 1 := by linarith
            have e : 2 * (-b / (c+1)) * b + (-b / (c+1))^2 * c = -(b^2 * (c+2)) / (c+1)^2 := by
              field_simp; ring
            rw [e] at h1
            have h2 : 0 ≤ -(b^2 * (c+2)) := by
              have := (div_nonneg_iff.mp h1)
              rcases this with h | h
              · exact h.1
              · nlinarith [h.2, sq_nonneg (c+1), sq_pos_of_pos hc1]
            nlinarith [sq_nonneg b]
          have hgr : ∀ s, ∑ a, Qhat n s a * D s a ≤ 0 := by
            intro s
            simp only [hDdef, mul_sub, Finset.sum_sub_distrib, hind', mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, if_true]
            have hz1 := hz'.1 s
            rw [sub_nonpos]
            calc ∑ a, Qhat n s a * z' (s,a) ≤ ∑ a, Qhat n s (amax s) * z' (s,a) :=
                  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hamax s a) (hz1.1 a)
              _ = Qhat n s (amax s) := by rw [← Finset.mul_sum]; erw [hz1.2]; rw [mul_one]
          have key : ∑ s, ∑ a, w s * Qf s a * D s a ≤ 0 := by
            have e1 : ∑ s, ∑ a, w s * Qf s a * D s a = ∑ s, w s * ∑ a, Qhat n s a * D s a - b := by
              simp only [hb, Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro s _
              apply Finset.sum_congr rfl; intro a _
              ring
            rw [e1, hb0, sub_zero]
            exact Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (hw0 s) (hgr s)
          rw [← sub_nonpos]
          convert key using 1
          simp only [← Finset.sum_sub_distrib, hDdef, PiLp.sub_apply]
          apply Finset.sum_congr rfl; intro s _
          apply Finset.sum_congr rfl; intro a _
          ring
        have := huniq3 n hn (yt (n+1)) hyt_agg hyt_max
        rw [hxstep, hystep, ← this, ih]
