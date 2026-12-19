-- Prove2me | solution 1 for DerivativeChainPrefixLaws.uniform_tower_conditional_area
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T10:57:27.656243+00:00
-- url     : https://prove2.me/submissions/07bc0a55-b278-42da-83d4-d0ec5be7a25b

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
import Definitions.hex_6d.hex_6e.Def_DerivativeChainAnalytic_CovarianceArea
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Theorems.hex_8f.hex_5a.Thm_DerivativeChainPrefixLaws_conditional_centered_moment
import Theorems.hex_c5.hex_99.Thm_DerivativeChainPrefixLaws_finite_covariance_area_telescope
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix
namespace DerivativeChainPrefixLaws
noncomputable section









theorem centeredMomentMatrix_posSemidef {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i,0 ≤ w i) (z : ι → ℂ) (u : ℂ) :
    (centeredMomentMatrix w z u).PosSemidef := by
  unfold centeredMomentMatrix
  apply Matrix.posSemidef_sum
  intro i _
  have hv : (vecMulVec (planarVector (z i-u)) (planarVector (z i-u))).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (planarVector (z i-u))
  exact hv.smul (hw i)





theorem centeredMomentMatrix_mixture {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (K : ι → κ → ℝ) (y : κ → ℂ) (u : ℂ) :
    centeredMomentMatrix (fun j => ∑ i,w i*K i j) y u=
      ∑ i,w i • centeredMomentMatrix (K i) y u := by
  simp only [centeredMomentMatrix,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

theorem total_covariance_identity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (K : ι → κ → ℝ) (x : ι → ℂ) (y : κ → ℂ) (u : ℂ)
    (hKs : ∀ i,∑ j,K i j=1) (hKm : ∀ i,∑ j,(K i j:ℂ)*y j=x i) :
    centeredMomentMatrix (fun j => ∑ i,w i*K i j) y u=
      centeredMomentMatrix w x u+(∑ i,w i • conditionalCovariance K x y i) := by
  rw [centeredMomentMatrix_mixture]
  calc
    _ = ∑ i,w i • (vecMulVec (planarVector (x i-u)) (planarVector (x i-u))+
        centeredMomentMatrix (K i) y (x i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [conditional_centered_moment (K i) y (x i) u (hKs i) (hKm i)]
    _ = _ := by simp only [smul_add,Finset.sum_add_distrib,centeredMomentMatrix,conditionalCovariance]

theorem uniform_covariance_disintegration (k : ℕ)
    (K : Fin (k+1) → Fin (k+2) → ℝ) (x : Fin (k+1) → ℂ) (y : Fin (k+2) → ℂ)
    (hKs : ∀ i,∑ j,K i j=1) (hKm : ∀ i,∑ j,(K i j:ℂ)*y j=x i)
    (hKcol : ∀ j,(∑ i,(k+1:ℝ)⁻¹*K i j)=(k+2:ℝ)⁻¹) (u : ℂ) :
    (∑ i,(k+1:ℝ)⁻¹ • conditionalCovariance K x y i)=
      centeredMomentMatrix (fun _ : Fin (k+2) => (k+2:ℝ)⁻¹) y u-
        centeredMomentMatrix (fun _ : Fin (k+1) => (k+1:ℝ)⁻¹) x u := by
  have H := total_covariance_identity (fun _ : Fin (k+1) => (k+1:ℝ)⁻¹) K x y u hKs hKm
  have hf : (fun j => ∑ i,(k+1:ℝ)⁻¹*K i j)=(fun _ : Fin (k+2) => (k+2:ℝ)⁻¹) := by
    funext j
    exact hKcol j
  rw [hf] at H
  rw [H]
  abel

end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
open DerivativeChainPrefixLaws




theorem solution (r : _root_.DerivativeChainContinuation.ComplexRootRows) (n : ℕ)
    (hstep : ∀ k<n,_root_.DerivativeChainContinuation.UniformPolynomialStep r k) :
    ∃ K : (k : ℕ) → Fin (k+1) → Fin (k+2) → ℝ,
      (∀ k<n,(∀ i j,0 ≤ K k i j) ∧ (∀ i,∑ j,K k i j=1) ∧
        (∀ i,∑ j,(K k i j:ℂ)*r (k+1) j=r k i) ∧
        (∀ j,(∑ i,(k+1:ℝ)⁻¹*K k i j)=(k+2:ℝ)⁻¹)) ∧
      (∑ k ∈ Finset.range n,∑ i,(k+1:ℝ)⁻¹*
        _root_.DerivativeChainPrefixLaws.matrixArea (_root_.DerivativeChainPrefixLaws.conditionalCovariance (K k) (r k) (r (k+1)) i)) ≤
      _root_.DerivativeChainPrefixLaws.matrixArea (_root_.DerivativeChainPrefixLaws.centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) (r n) (r 0 0)) := by
  classical
  let K : (k : ℕ) → Fin (k+1) → Fin (k+2) → ℝ :=
    fun k => if hk : k<n then Classical.choose (hstep k hk).2 else fun _ _ => 0
  have hK (k : ℕ) (hk : k<n) :
      (∀ i j,0 ≤ K k i j) ∧ (∀ i,∑ j,K k i j=1) ∧
      (∀ i,∑ j,(K k i j:ℂ)*r (k+1) j=r k i) ∧
      (∀ j,(∑ i,(k+1:ℝ)⁻¹*K k i j)=(k+2:ℝ)⁻¹) := by
    simpa only [K,dif_pos hk] using Classical.choose_spec (hstep k hk).2
  let S : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k =>
    _root_.DerivativeChainPrefixLaws.centeredMomentMatrix (fun _ : Fin (k+1) => (k+1:ℝ)⁻¹) (r k) (r 0 0)
  let G : (k : ℕ) → Fin (k+1) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k => _root_.DerivativeChainPrefixLaws.conditionalCovariance (K k) (r k) (r (k+1))
  have hG (k : ℕ) (hk : k<n) (i : Fin (k+1)) : (G k i).PosSemidef :=
    _root_.DerivativeChainPrefixLaws.centeredMomentMatrix_posSemidef (K k i) ((hK k hk).1 i) (r (k+1)) (r k i)
  have hS0 : S 0=0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S,_root_.DerivativeChainPrefixLaws.centeredMomentMatrix,_root_.DerivativeChainPrefixLaws.planarVector]
  have hSD (k : ℕ) (hk : k<n) : S (k+1)-S k=∑ i,(k+1:ℝ)⁻¹ • G k i := by
    have hc : ((k+1:ℕ):ℝ)+1=(k+2:ℝ) := by push_cast; ring
    simpa only [S,G,hc] using (_root_.DerivativeChainPrefixLaws.uniform_covariance_disintegration k (K k) (r k) (r (k+1))
      (hK k hk).2.1 (hK k hk).2.2.1 (hK k hk).2.2.2 (r 0 0)).symm
  exact ⟨K,hK,_root_.DerivativeChainPrefixLaws.finite_covariance_area_telescope S G n hG hS0 hSD⟩
