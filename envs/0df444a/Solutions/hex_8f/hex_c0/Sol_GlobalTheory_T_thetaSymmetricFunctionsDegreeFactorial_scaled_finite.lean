-- Prove2me | solution 1 for GlobalTheory.T.thetaSymmetricFunctionsDegreeFactorial_scaled_finite
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:33:19.266466+00:00
-- url     : https://prove2.me/submissions/b7079e90-cd34-4d92-9624-96ddee3b7a3a

import Mathlib
import Definitions.hex_1e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSymmetricFunctionsDegreeFactorialScaledFini
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_ab.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSymmetricFunctionsDegreeFactorialScaledFiniStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

namespace P2M_8fc003aa

noncomputable def vietaPoly {K : Type} [Field K] (N : ℕ) (σ : Fin N → K) : Polynomial K :=
  (∑ j : Fin N, (-1 : Polynomial K) ^ ((j : ℕ) + 1) *
    (Polynomial.C (σ j) * Polynomial.X ^ (N - ((j : ℕ) + 1)))) + Polynomial.X ^ N

theorem vietaPoly_eq {K : Type} [Field K] (N : ℕ) (s : Multiset K) (hs : Multiset.card s = N) :
    vietaPoly N (fun j => s.esymm ((j : ℕ) + 1)) = (s.map fun t => Polynomial.X - Polynomial.C t).prod := by
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, hs, Finset.sum_range_succ', vietaPoly]
  have h0 : s.esymm 0 = 1 := by simp [Multiset.esymm]
  rw [h0]
  congr 1
  · exact Fin.sum_univ_eq_sum_range (fun j => (-1 : Polynomial K) ^ (j + 1) *
      (Polynomial.C (s.esymm (j + 1)) * Polynomial.X ^ (N - (j + 1)))) N
  · rw [pow_zero, Polynomial.C_1, _root_.one_mul, _root_.one_mul, Nat.sub_zero]

end P2M_8fc003aa

theorem solution : ∀ (K : Type) [Field K] [IsAlgClosed K] (N : ℕ) (e : Fin N → K), ∃ T : Finset (Fin N → K), ∀ (c : Fin N → K) (a : K), a ≠ 0 → (∀ j, symTup c j = a * e j) → ∃ mu : K, mu ≠ 0 ∧ (fun b => mu * c b) ∈ T := by
  intro K _ _ N e
  classical
  have hdvd : ∀ j : Fin N, ((j : ℕ) + 1) ∣ N.factorial := fun j =>
    Nat.dvd_factorial (Nat.succ_pos _) j.2
  have hk : ∀ j : Fin N, 0 < N.factorial / ((j : ℕ) + 1) := fun j =>
    Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos N) (hdvd j)) (Nat.succ_pos _)
  let Z : Fin N → Finset K := fun j =>
    (Polynomial.X ^ (N.factorial / ((j : ℕ) + 1)) - Polynomial.C (e j)).roots.toFinset
  let R : Finset K := (Fintype.piFinset Z).biUnion
    (fun σ => (P2M_8fc003aa.vietaPoly N σ).roots.toFinset)
  refine ⟨Fintype.piFinset (fun _ => R), ?_⟩
  intro c a ha hc
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (Nat.factorial_pos N)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.factorial_pos N).ne'] at hw
    exact inv_ne_zero ha hw.symm
  refine ⟨w, hw0, ?_⟩
  have hcard : Multiset.card (Finset.univ.val.map (fun b => w * c b)) = N := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hsym : ∀ j : Fin N, (Finset.univ.val.map (fun b => w * c b)).esymm ((j : ℕ) + 1) ^
      (N.factorial / ((j : ℕ) + 1)) = e j := by
    intro j
    have h1 : Finset.univ.val.map (fun b => w * c b) = (Finset.univ.val.map c).map (w • ·) := by
      rw [Multiset.map_map]; rfl
    have h2 := hc j
    unfold GlobalTheory.UMin.symTup at h2
    rw [h1, ← Multiset.pow_smul_esymm, smul_eq_mul, mul_pow, ← pow_mul,
      Nat.mul_div_cancel' (hdvd j), hw, h2, ← _root_.mul_assoc, inv_mul_cancel₀ ha, _root_.one_mul]
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_biUnion]
  refine ⟨fun j => (Finset.univ.val.map (fun b => w * c b)).esymm ((j : ℕ) + 1), ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro j
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (hk j) (e j)),
      Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, hsym j, sub_self]
  · rw [Multiset.mem_toFinset, P2M_8fc003aa.vietaPoly_eq N _ hcard,
      Polynomial.roots_multiset_prod_X_sub_C]
    exact Multiset.mem_map_of_mem (fun b => w * c b) (Finset.mem_univ i)
