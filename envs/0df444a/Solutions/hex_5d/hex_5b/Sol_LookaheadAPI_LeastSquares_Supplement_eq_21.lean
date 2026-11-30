-- Prove2me | solution 1 for LookaheadAPI.LeastSquares.Supplement.eq_21
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:28:40.398404+00:00
-- url     : https://prove2.me/submissions/639171a5-7843-4226-ab9d-825b29c74006

import Mathlib
import Definitions.hex_8c.hex_8b.Def_LookaheadAPI_LeastSquares_MDP
import Definitions.hex_e2.hex_fa.Def_LookaheadAPI_LeastSquares_LSOperator
import Definitions.hex_3a.hex_76.Def_LookaheadAPI_LeastSquares_Algorithms
import Definitions.hex_b0.hex_81.Def_LookaheadAPI_LeastSquares_Supplement_Algorithm4
import Definitions.hex_1d.hex_5f.Def_LookaheadAPI_LeastSquares_Supplement_GDConstants
open Matrix

open LookaheadAPI
open LookaheadAPI.LeastSquares
open LookaheadAPI.LeastSquares.Supplement

/-- Appendix E, eq. (21) (arXiv:2109.13419v7, pp. 23–25): in a run of Algorithm 4 under
Assumption 1, let `θ̃` be a minimiser of the least-squares objective
`∑_{i ∈ 𝒟_k} ((Φθ)(i) − Ĵ^{μ_{k+1}}(i))²` of iteration `k` (the paper's `θ̃^{μ_{k+1}}`, unique under
Assumption 1). Then every gradient step contracts the Euclidean distance to `θ̃` by `α_{GD,γ}`,
`‖θ_{k+1,ℓ} − θ̃‖_2 ≤ α_{GD,γ} ‖θ_{k+1,ℓ−1} − θ̃‖_2` for `ℓ = 1, …, η`, and
`‖θ_{k+1} − θ̃‖_2 ≤ α_{GD,γ}^η ‖θ_k − θ̃‖_2`. Here `θ_{k+1,ℓ}` is the `ℓ`-fold gradient iterate
from `θ_k`. No condition on the step size `γ` is assumed. -/
theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
    [DecidableEq A] [Nonempty A] (M : MDP S A) {d : ℕ} (Φ : Matrix S (Fin d) ℝ)
    (D : ℕ → Finset S) (m H : ℕ) (hH : 1 ≤ H) (εLA εPE γ : ℝ) (η : ℕ)
    (J : ℕ → S → ℝ) (μ : ℕ → S → A) (w : ℕ → S → ℝ) (θ : ℕ → Fin d → ℝ)
    (hA1 : Assumption1 Φ D w εPE)
    (hrun : IsRunAlg4 M Φ D m H εLA γ η J μ w θ) (k : ℕ) (θt : Fin d → ℝ)
    (hθt : ∀ θ' : Fin d → ℝ,
      ∑ i ∈ D k, ((Φ *ᵥ θt) i - noisyReturn M m H (J k) (μ (k + 1)) (w (k + 1)) i) ^ 2 ≤
        ∑ i ∈ D k, ((Φ *ᵥ θ') i - noisyReturn M m H (J k) (μ (k + 1)) (w (k + 1)) i) ^ 2) :
    (∀ ℓ : ℕ, ℓ < η →
      norm2 ((gdStep Φ (D k) γ (noisyReturn M m H (J k) (μ (k + 1)) (w (k + 1))))^[ℓ + 1] (θ k)
          - θt) ≤
        alphaGD Φ D γ *
          norm2 ((gdStep Φ (D k) γ
            (noisyReturn M m H (J k) (μ (k + 1)) (w (k + 1))))^[ℓ] (θ k) - θt)) ∧
    norm2 (θ (k + 1) - θt) ≤ alphaGD Φ D γ ^ η * norm2 (θ k - θt) := by
      set Jh := noisyReturn M m H (J k) (μ (k + 1)) (w (k + 1)) with hJh
      set F := featuresOn Φ (D k) with hF
      set b := restrictTo (D k) *ᵥ Jh with hb
      set G := gram Φ (D k) with hGdef
      have hGF : G = Fᵀ * F := rfl
      -- norm2 as dot product
      have hn2 : ∀ v : Fin d → ℝ, norm2 v = Real.sqrt (v ⬝ᵥ v) := by
        intro v; unfold norm2; congr 1; simp [dotProduct, sq]
      -- objective rewrite
      have hobj : ∀ θ' : Fin d → ℝ,
          ∑ i ∈ D k, ((Φ *ᵥ θ') i - Jh i) ^ 2 = (F *ᵥ θ' - b) ⬝ᵥ (F *ᵥ θ' - b) := by
        intro θ'
        rw [← Finset.sum_coe_sort (D k)]
        unfold dotProduct
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have h1 : (F *ᵥ θ') i = (Φ *ᵥ θ') i := rfl
        have h2 : b i = Jh i := by
          simp [hb, restrictTo, mulVec, dotProduct]
        simp [h1, h2, sq]
      -- normal equations
      have hnormal : Fᵀ *ᵥ (F *ᵥ θt - b) = 0 := by
        set r0 := F *ᵥ θt - b
        set g := Fᵀ *ᵥ r0
        have key : ∀ t : ℝ, 2 * t * (g ⬝ᵥ g) ≤ t ^ 2 * ((F *ᵥ g) ⬝ᵥ (F *ᵥ g)) := by
          intro t
          have h := hθt (θt - t • g)
          rw [hobj, hobj] at h
          have e : F *ᵥ (θt - t • g) - b = r0 - t • (F *ᵥ g) := by
            rw [mulVec_sub, mulVec_smul]; simp only [r0]; abel
          rw [e] at h
          have e2 : r0 ⬝ᵥ (F *ᵥ g) = g ⬝ᵥ g := by
            rw [dotProduct_mulVec, ← mulVec_transpose]
          have hexp : (r0 - t • (F *ᵥ g)) ⬝ᵥ (r0 - t • (F *ᵥ g)) =
              r0 ⬝ᵥ r0 - 2 * t * (r0 ⬝ᵥ (F *ᵥ g)) + t ^ 2 * ((F *ᵥ g) ⬝ᵥ (F *ᵥ g)) := by
            simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, dotProduct_comm (F *ᵥ g) r0]
            ring
          rw [hexp, e2] at h
          change r0 ⬝ᵥ r0 ≤ _ at h
          nlinarith
        have hq : 0 ≤ g ⬝ᵥ g := dotProduct_self_star_nonneg g |>.trans_eq' (by simp) 
        have hp : 0 ≤ (F *ᵥ g) ⬝ᵥ (F *ᵥ g) := by
          simpa using dotProduct_self_star_nonneg (F *ᵥ g)
        have h0 : g ⬝ᵥ g = 0 := by
          set q := g ⬝ᵥ g
          set p := (F *ᵥ g) ⬝ᵥ (F *ᵥ g)
          have := key (q / (p + 1))
          have hp1 : 0 < p + 1 := by linarith
          rw [div_pow] at this
          have : q ^ 2 ≤ 0 := by
            field_simp at this
            nlinarith
          nlinarith
        exact dotProduct_self_eq_zero.mp h0
      have hstep : ∀ x, gdStep Φ (D k) γ Jh x - θt = (x - θt) - γ • (G *ᵥ (x - θt)) := by
        intro x
        have h1 : Fᵀ *ᵥ (F *ᵥ x - b) = G *ᵥ (x - θt) := by
          calc Fᵀ *ᵥ (F *ᵥ x - b) = Fᵀ *ᵥ (F *ᵥ x - b) - Fᵀ *ᵥ (F *ᵥ θt - b) := by
                  rw [hnormal, sub_zero]
            _ = Fᵀ *ᵥ (F *ᵥ (x - θt)) := by
                  rw [← mulVec_sub, mulVec_sub F x θt]; congr 1; abel
            _ = G *ᵥ (x - θt) := by rw [mulVec_mulVec, hGF]
        unfold gdStep
        rw [← hF, ← hb, h1]
        abel
      have hG : G.IsHermitian := gram_isHermitian Φ (D k)
      set α := alphaGD Φ D γ with hα
      have hα0 : 0 ≤ α := Real.iSup_nonneg (fun _ => Real.iSup_nonneg (fun _ => abs_nonneg _))
      have hαi : ∀ i, |1 - γ * hG.eigenvalues i| ≤ α := by
        intro i
        have hfin : BddAbove (Set.range (fun k' : ℕ => ⨆ i : Fin d, |1 - γ * gramEig Φ (D k') i|)) := by
          have : Set.range (fun k' : ℕ => ⨆ i : Fin d, |1 - γ * gramEig Φ (D k') i|) ⊆
              Set.range (fun s : Finset S => ⨆ i : Fin d, |1 - γ * gramEig Φ s i|) := by
            rintro _ ⟨k', rfl⟩; exact ⟨D k', rfl⟩
          exact ((Set.finite_range _).subset this).bddAbove
        calc |1 - γ * hG.eigenvalues i| ≤ ⨆ i : Fin d, |1 - γ * gramEig Φ (D k) i| :=
              le_ciSup (f := fun i : Fin d => |1 - γ * gramEig Φ (D k) i|)
                (Set.finite_range _).bddAbove i
          _ ≤ α := le_ciSup hfin k
      have heig : ∀ z : Fin d → ℝ, norm2 (z - γ • (G *ᵥ z)) ≤ α * norm2 z := by
        intro z
        set U : Matrix (Fin d) (Fin d) ℝ := (hG.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) with hU
        have hstar : star U = Uᵀ := by
          rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
        have hUU : Uᵀ * U = 1 := by
          rw [← hstar]; exact Unitary.coe_star_mul_self _
        have hUU' : U * Uᵀ = 1 := by
          rw [← hstar]; exact Unitary.coe_mul_star_self _
        have hspec : G = U * diagonal hG.eigenvalues * Uᵀ := by
          conv_lhs => rw [hG.spectral_theorem]
          rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp, ← hstar]
        set y := Uᵀ *ᵥ z with hy
        have hz : z = U *ᵥ y := by rw [hy, mulVec_mulVec, hUU', one_mulVec]
        set c : Fin d → ℝ := fun i => (1 - γ * hG.eigenvalues i) * y i with hc
        have hrep : z - γ • (G *ᵥ z) = U *ᵥ c := by
          have : G *ᵥ z = U *ᵥ (diagonal hG.eigenvalues *ᵥ y) := by
            have e : G *ᵥ z = (U * diagonal hG.eigenvalues * Uᵀ) *ᵥ z := by rw [← hspec]
            rw [e, ← mulVec_mulVec, ← mulVec_mulVec]
          rw [this]
          conv_lhs => rw [hz]
          rw [← mulVec_smul, ← mulVec_sub]
          congr 1
          ext i
          simp [hc, mulVec_diagonal]
          ring
        have hiso : ∀ v, (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ v := by
          intro v
          rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hUU, one_mulVec, dotProduct_comm]
        have hyz : y ⬝ᵥ y = z ⬝ᵥ z := by rw [hz, hiso]
        have hcc : c ⬝ᵥ c ≤ α ^ 2 * (y ⬝ᵥ y) := by
          unfold dotProduct
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun i _ => ?_)
          simp only [hc]
          have h1 := hαi i
          have h2 : (1 - γ * hG.eigenvalues i) ^ 2 ≤ α ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          nlinarith [sq_nonneg (y i)]
        rw [hrep, hn2, hn2, hiso, ← hyz]
        calc Real.sqrt (c ⬝ᵥ c) ≤ Real.sqrt (α ^ 2 * (y ⬝ᵥ y)) := Real.sqrt_le_sqrt hcc
          _ = α * Real.sqrt (y ⬝ᵥ y) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hα0]
      have hone : ∀ x, norm2 (gdStep Φ (D k) γ Jh x - θt) ≤ α * norm2 (x - θt) := by
        intro x; rw [hstep]; exact heig _
      have hiter : ∀ ℓ : ℕ, norm2 ((gdStep Φ (D k) γ Jh)^[ℓ] (θ k) - θt) ≤ α ^ ℓ * norm2 (θ k - θt) := by
        intro ℓ
        induction ℓ with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          calc _ ≤ α * norm2 ((gdStep Φ (D k) γ Jh)^[n] (θ k) - θt) := hone _
            _ ≤ α * (α ^ n * norm2 (θ k - θt)) := mul_le_mul_of_nonneg_left ih hα0
            _ = α ^ (n + 1) * norm2 (θ k - θt) := by ring
      refine ⟨fun ℓ _ => ?_, ?_⟩
      · rw [Function.iterate_succ_apply']; exact hone _
      · rw [(hrun.2 k).2.1]; exact hiter η
