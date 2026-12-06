-- Prove2me | solution 1 for GlobalTheory.T.fockHarmonics_sup_coinvariants_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:09:39.770172+00:00
-- url     : https://prove2.me/submissions/12585b51-7027-4ade-8e5c-d8558f2664a9

import Mathlib
import Definitions.hex_21.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsSupCoinvariantsEqTop
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_64.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsSupCoinvariantsEqTopStatement
import Theorems.hex_11.hex_d6.Thm_Formalism_BasicNotions_TH_omAct_apply
import Theorems.hex_9e.hex_64.Thm_GlobalTheory_FockDeg_downOp_mem
import Theorems.hex_58.hex_13.Thm_GlobalTheory_FockDeg_minusPart_omAct
import Theorems.hex_b8.hex_3a.Thm_GlobalTheory_FockDeg_omAct_eq_parts
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial GlobalTheory.JointHarm
namespace GlobalTheory.FischerParts
theorem exists_fockIP (σ : Type) [DecidableEq σ] :
    ∃ ι : MvPolynomial σ ℂ →ₗ[ℂ] lp (fun _ : σ →₀ ℕ => ℂ) 2,
      IsFockIP ι ∧ Function.Injective ι := by
  classical
  let w : (σ →₀ ℕ) → ℕ := fun α => α.prod fun _ k => k.factorial
  have hw : ∀ α, w α ≠ 0 := fun α => Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _
  let v : (σ →₀ ℕ) → lp (fun _ : σ →₀ ℕ => ℂ) 2 := fun α => lp.single 2 α (√(w α) : ℝ)
  have hv : ∀ α β, inner ℂ (v α) (v β) = if α = β then (w α : ℂ) else 0 := by
    intro α β
    simp only [v, lp.inner_single_left, lp.single_apply, Pi.single_apply]
    split_ifs with h
    · subst h
      simp only [RCLike.inner_apply, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    · simp
  refine ⟨(basisMonomials σ ℂ).constr ℂ v, fun α β => ?_, ?_⟩
  · have e : ∀ α, (basisMonomials σ ℂ).constr ℂ v (monomial α 1) = v α := fun α => by
      have := (basisMonomials σ ℂ).constr_basis ℂ v α
      rwa [coe_basisMonomials] at this
    rw [e, e, hv]
    simp [w, Finsupp.prod]
  · refine (basisMonomials σ ℂ).injective_constr_of_linearIndependent ?_
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun α h => hw α ?_) fun α β h => ?_
    · have := hv α α
      rw [h, inner_zero_left, if_pos rfl] at this
      exact_mod_cast this.symm
    · exact (hv α β).trans (if_neg h)
end GlobalTheory.FischerParts
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Lines
variable {p q r s : ℕ}
theorem dnOp_apply (M : Matrix (Ln p q r s) (Ln p q r s) ℂ) (P : Pol p q r s) :
    dnOp M P = ∑ l, ∑ l', if linePos l then 0 else -M l l' • pderiv l (pderiv l' P) := by
  simp only [dnOp, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  split_ifs <;> rfl
end Lines
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Lines
variable {p q r s : ℕ}
theorem dnOp_homog (M : Matrix (Ln p q r s) (Ln p q r s) ℂ) (d : ℕ) (P : Pol p q r s)
    (hP : P.IsHomogeneous d) : (dnOp M P).IsHomogeneous (d - 2) := by
  rw [dnOp_apply]
  refine IsHomogeneous.sum _ _ _ fun l _ => IsHomogeneous.sum _ _ _ fun l' _ => ?_
  split_ifs
  · exact isHomogeneous_zero _ _ _
  · exact (homogeneousSubmodule _ ℂ (d - 2)).smul_mem _ (hP.pderiv.pderiv)
end Lines
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
theorem exists_orth {V H : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ι : V →ₗ[ℂ] H) (R : Submodule ℂ V) [FiniteDimensional ℂ R] (w : V) :
    ∃ u ∈ R, ∀ v ∈ R, inner ℂ (ι v) (ι (w - u)) = 0 := by
  obtain ⟨_, ⟨u, hu, rfl⟩, o, ho, e⟩ := Submodule.exists_add_mem_mem_orthogonal (K := R.map ι) (ι w)
  refine ⟨u, hu, fun v hv => ?_⟩
  rw [map_sub, e, add_sub_cancel_left]
  exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hv) ho
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Adjoint
variable {σ : Type} [DecidableEq σ] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : MvPolynomial σ ℂ →ₗ[ℂ] H}
theorem monomial_eq_smul (m : σ →₀ ℕ) (c : ℂ) :
    monomial m c = c • (monomial m 1 : MvPolynomial σ ℂ) := by simp [smul_monomial]
end Adjoint
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Adjoint
variable {σ : Type} [DecidableEq σ] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : MvPolynomial σ ℂ →ₗ[ℂ] H}
theorem inner_X_mul (h : IsFockIP ι) (i : σ) (P Q : MvPolynomial σ ℂ) :
    inner ℂ (ι (X i * P)) (ι Q) = inner ℂ (ι P) (ι (pderiv i Q)) := by
  induction P using MvPolynomial.induction_on' with
  | add P P' hP hP' => simp only [mul_add, map_add, inner_add_left, hP, hP']
  | monomial α c =>
    induction Q using MvPolynomial.induction_on' with
    | add Q Q' hQ hQ' => simp only [map_add, inner_add_right, hQ, hQ']
    | monomial β d =>
      rw [monomial_eq_smul α c, monomial_eq_smul β d, mul_smul_comm, Derivation.map_smul]
      simp only [map_smul, inner_smul_left, inner_smul_right]
      congr 2
      rw [pderiv_monomial, monomial_eq_smul (β - _), map_smul, inner_smul_right, X, monomial_mul,
        one_mul, h, h, one_mul]
      by_cases e : Finsupp.single i 1 + α = β
      · subst e
        rw [if_pos rfl, if_pos (by simp)]
        rw [Finsupp.prod_of_support_subset _ (s := insert i α.support) _ _ (by simp),
          Finsupp.prod_of_support_subset α (s := insert i α.support)
            (Finset.subset_insert _ _) _ (by simp),
          ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self i _),
          ← Finset.mul_prod_erase (insert i α.support) _ (Finset.mem_insert_self i _), ← mul_assoc]
        · congr 1
          · simp [add_comm 1, Nat.factorial_succ]
          · refine Finset.prod_congr rfl fun j hj => ?_
            simp [Finsupp.single_apply, (Finset.ne_of_mem_erase hj).symm]
        · intro j hj
          by_cases hji : j = i
          · simp [hji]
          · simpa [hji, Finsupp.single_apply, Ne.symm hji] using hj
      · rw [if_neg e]
        by_cases hb : β i = 0
        · simp [hb]
        · rw [if_neg, mul_zero]
          rintro rfl
          apply e
          ext j
          by_cases hji : j = i
          · subst hji; simp; omega
          · simp [Ne.symm hji]
end Adjoint
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Lines
variable {p q r s : ℕ}
theorem upOp_apply (M : Matrix (Ln p q r s) (Ln p q r s) ℂ) (P : Pol p q r s) :
    upOp M P = ∑ l, ∑ l', if linePos l then M l l' • (X l * X l' * P) else 0 := by
  simp only [upOp, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  split_ifs <;> rfl
end Lines
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Lines
variable {p q r s : ℕ}
theorem inner_upOp {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Pol p q r s →ₗ[ℂ] H} (hι : IsFockIP ι) {M : Matrix (Ln p q r s) (Ln p q r s) ℂ}
    (h : Odd' M) (Q P : Pol p q r s) :
    inner ℂ (ι (upOp M Q)) (ι P) = -inner ℂ (ι Q) (ι (dnOp M.conjTranspose P)) := by
  rw [upOp_apply, dnOp_apply, Finset.sum_comm]
  simp only [map_sum, sum_inner, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  by_cases e : linePos l' = linePos l
  · simp [h l' l e]
  · cases h1 : linePos l <;> cases h2 : linePos l' <;> simp_all [mul_assoc]
    rw [inner_smul_left, inner_smul_right, inner_X_mul hι, inner_X_mul hι]
end Lines
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Lines
variable {p q r s : ℕ}
theorem dnOp_low (M : Matrix (Ln p q r s) (Ln p q r s) ℂ) (d : ℕ) (hd : d < 2) (P : Pol p q r s)
    (hP : P.IsHomogeneous d) : dnOp M P = 0 := by
  rw [dnOp_apply]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' _ => ?_
  split_ifs
  · rfl
  · have h : (pderiv l' P).IsHomogeneous 0 := by
      have := hP.pderiv (i := l')
      rwa [show d - 1 = 0 by omega] at this
    rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 h), pderiv_C,
      smul_zero]
end Lines
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Lines
variable {p q r s : ℕ}
theorem omAct_odd {M : Matrix (Ln p q r s) (Ln p q r s) ℂ} (h : Odd' M) :
    omAct p q r s M = upOp M + dnOp M := by
  rw [omAct_apply, upOp, dnOp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l' _ => ?_
  by_cases e : linePos l = linePos l'
  · simp [h l l' e]
  · have hne : l ≠ l' := fun h => e (by rw [h])
    cases h1 : linePos l <;> cases h2 : linePos l' <;> simp_all [omE, raiB, lowB]
    rfl
end Lines
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Parts
variable {σ : Type}
theorem parts_of_add (U D : Module.End ℂ (MvPolynomial σ ℂ))
    (hU : ∀ d P, P.IsHomogeneous d → (U P).IsHomogeneous (d + 2))
    (hD : ∀ d P, P.IsHomogeneous d → (D P).IsHomogeneous (d - 2))
    (hD0 : ∀ d < 2, ∀ P, P.IsHomogeneous d → D P = 0) (P : MvPolynomial σ ℂ) :
    plusPart (U + D) P = U P ∧ minusPart (U + D) P = D P := by
  have hh := fun d => homogeneousComponent_isHomogeneous d P
  have key : ∀ (T : Module.End ℂ (MvPolynomial σ ℂ)),
      ∑ᶠ d, T (homogeneousComponent d P) = T P := by
    intro T
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (P.totalDegree + 1)), ← map_sum,
      sum_homogeneousComponent]
    intro d hd
    by_contra h
    exact hd (by simp only; rw [homogeneousComponent_eq_zero _ _ (by simpa using h), map_zero])
  constructor
  · rw [← key U, plusPart]
    refine finsum_congr fun d => ?_
    rw [LinearMap.add_apply, map_add, homogeneousComponent_of_mem (hU _ _ (hh d)), if_pos rfl,
      homogeneousComponent_of_mem (hD _ _ (hh d)), if_neg (by omega), add_zero]
  · have h2 : ∀ d, homogeneousComponent d ((U + D) (homogeneousComponent (d + 2) P)) =
        D (homogeneousComponent (d + 2) P) := fun d => by
      rw [LinearMap.add_apply, map_add, homogeneousComponent_of_mem (hU _ _ (hh _)),
        if_neg (by omega), homogeneousComponent_of_mem (hD _ _ (hh _)), if_pos (by omega), zero_add]
    rw [minusPart, finsum_congr h2, ← key D]
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (P.totalDegree + 1)),
      finsum_eq_sum_of_support_subset (s := Finset.range (P.totalDegree + 1 + 1 + 1)),
      Finset.sum_range_succ' _ (P.totalDegree + 1 + 1),
      Finset.sum_range_succ' (fun k => D (homogeneousComponent (k + 1) P)) (P.totalDegree + 1),
      hD0 0 (by omega) _ (hh 0), hD0 (0 + 1) (by omega) _ (hh _)]
    · simp
    all_goals
      intro d hd
      by_contra h
      exact hd (by
        simp only
        rw [homogeneousComponent_eq_zero _ _ (by simp at h; omega), map_zero])
end Parts
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Lines
variable {p q r s : ℕ}
theorem upOp_homog (M : Matrix (Ln p q r s) (Ln p q r s) ℂ) (d : ℕ) (P : Pol p q r s)
    (hP : P.IsHomogeneous d) : (upOp M P).IsHomogeneous (d + 2) := by
  rw [upOp_apply]
  refine IsHomogeneous.sum _ _ _ fun l _ => IsHomogeneous.sum _ _ _ fun l' _ => ?_
  split_ifs
  · refine (homogeneousSubmodule _ ℂ (d + 2)).smul_mem _ ?_
    have := ((isHomogeneous_X ℂ l).mul (isHomogeneous_X ℂ l')).mul hP
    rwa [add_comm] at this
  · exact isHomogeneous_zero _ _ _
end Lines
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Lines
variable {p q r s : ℕ}
theorem parts_omAct {M : Matrix (Ln p q r s) (Ln p q r s) ℂ} (h : Odd' M) (P : Pol p q r s) :
    plusPart (omAct p q r s M) P = upOp M P ∧ minusPart (omAct p q r s M) P = dnOp M P := by
  rw [omAct_odd h]
  exact parts_of_add _ _ (upOp_homog M) (dnOp_homog M) (dnOp_low M) P
end Lines
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Lines
variable {p q r s : ℕ}
theorem fischer {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Pol p q r s →ₗ[ℂ] H} (hι : IsFockIP ι) (hinj : Function.Injective ι)
    (S : Set (Matrix (Ln p q r s) (Ln p q r s) ℂ)) (hS : ∀ M ∈ S, Odd' M)
    (hS' : ∀ M ∈ S, ∃ N ∈ S, M = N.conjTranspose) (d : ℕ) (K R : Set (Pol p q r s))
    (hK : ∀ P, (∀ M ∈ S, minusPart (omAct p q r s M) P = 0) → P ∈ K)
    (hR : ∀ P, P ∈ R ↔ ∃ Q ∈ homog (Ln p q r s) d, ∃ M ∈ S, P = plusPart (omAct p q r s M) Q) :
    homog (Ln p q r s) (d + 2) =
      (homog (Ln p q r s) (d + 2) ⊓ Submodule.span ℂ K) ⊔ Submodule.span ℂ R := by
  have hle : Submodule.span ℂ R ≤ homog (Ln p q r s) (d + 2) := by
    refine Submodule.span_le.2 fun P hP => ?_
    obtain ⟨Q, hQ, M, hM, rfl⟩ := (hR P).1 hP
    rw [(parts_omAct (hS M hM) Q).1]
    exact upOp_homog M d Q hQ
  refine le_antisymm (fun P hP => ?_) (sup_le inf_le_left hle)
  have := Submodule.finiteDimensional_of_le hle
  obtain ⟨u, hu, ho⟩ := exists_orth ι (Submodule.span ℂ R) P
  have hh := Submodule.sub_mem _ hP (hle hu)
  rw [← sub_add_cancel P u]
  refine Submodule.add_mem_sup ⟨hh, Submodule.subset_span (hK _ fun M hM => ?_)⟩ hu
  obtain ⟨N, hN, rfl⟩ := hS' M hM
  rw [(parts_omAct (hS _ hM) _).2]
  have h1 := ho _ (Submodule.subset_span ((hR _).2
    ⟨_, dnOp_homog N.conjTranspose (d + 2) _ hh, N, hN, rfl⟩))
  rw [(parts_omAct (hS _ hN) _).1, inner_upOp hι (hS _ hN), neg_eq_zero, inner_self_eq_zero] at h1
  exact hinj (h1.trans (map_zero ι).symm)
end Lines
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Lines
variable {p q r s : ℕ}
theorem isPC_conjTranspose {Z : Mat p q} (h : IsPC Z) : IsPC Z.conjTranspose := by
  intro a b hab
  rw [Matrix.conjTranspose_apply, h b a, star_zero]
  rcases a with a | a <;> rcases b with b | b <;> simp_all [sameBlock]
end Lines
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Lines
variable {p q r s : ℕ}
theorem lineKroneckerLeftMatrix_conjTranspose (Z : Mat p q) :
    kron1 r s Z = (kron1 r s Z.conjTranspose).conjTranspose := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp [kron1, Matrix.one_apply, eq_comm]
  split_ifs <;> simp
end Lines
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Lines
variable {p q r s : ℕ}
theorem lineKroneckerRightMatrix_conjTranspose (Z : Mat r s) :
    kron2 p q Z = (kron2 p q Z.conjTranspose).conjTranspose := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp [kron2, Matrix.one_apply, eq_comm]
  split_ifs <;> simp
end Lines
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Lines
variable {p q r s : ℕ}
theorem odd_kron1 {Z : Mat p q} (h : IsPC Z) : Odd' (kron1 r s Z) := by
  rintro ⟨a, c⟩ ⟨b, d⟩ e
  by_cases hcd : c = d
  · subst hcd
    have : sameBlock a b := by
      rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
        simp_all [linePos, sameBlock]
    simp [kron1, h a b this]
  · simp [kron1, hcd]
end Lines
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.JointHarm
section Lines
variable {p q r s : ℕ}
theorem odd_kron2 {Z : Mat r s} (h : IsPC Z) : Odd' (kron2 p q Z) := by
  rintro ⟨a, c⟩ ⟨b, d⟩ e
  by_cases hab : a = b
  · subst hab
    have : sameBlock c d := by
      rcases a with a | a <;> rcases d with d | d <;> rcases c with c | c <;>
        simp_all [linePos, sameBlock]
    simp [kron2, h c d this]
  · simp [kron2, hab]
end Lines
end GlobalTheory.JointHarm
end
end
section
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial GlobalTheory.JointHarm
namespace GlobalTheory.FischerParts
theorem fischer_parts : ∀ (p q r s d : ℕ), (homog (Ix p q × Ix r s) (d + 2) = (homog (Ix p q × Ix r s) (d + 2) ⊓ Submodule.span ℂ (harm2 p q r s)) ⊔ Submodule.span ℂ {R | ∃ Q ∈ homog (Ix p q × Ix r s) d, ∃ Z : Mat p q, IsPC Z ∧ R = plusPart (fockAct1 p q r s Z) Q}) ∧ (homog (Ix p q × Ix r s) (d + 2) = (homog (Ix p q × Ix r s) (d + 2) ⊓ Submodule.span ℂ (harm1 p q r s)) ⊔ Submodule.span ℂ {R | ∃ Q ∈ homog (Ix p q × Ix r s) d, ∃ Z : Mat r s, IsPC Z ∧ R = plusPart (fockAct2 p q r s Z) Q}) ∧ (homog (Ix p q × Ix r s) (d + 2) = (homog (Ix p q × Ix r s) (d + 2) ⊓ Submodule.span ℂ (jointHarm p q r s)) ⊔ Submodule.span ℂ {R | ∃ Q ∈ homog (Ix p q × Ix r s) d, (∃ Z : Mat p q, IsPC Z ∧ R = plusPart (fockAct1 p q r s Z) Q) ∨ ∃ Z : Mat r s, IsPC Z ∧ R = plusPart (fockAct2 p q r s Z) Q}) := by
  intro p q r s d
  obtain ⟨ι, hι, hinj⟩ := exists_fockIP (Ln p q r s)
  refine ⟨fischer hι hinj {M | ∃ Z, IsPC Z ∧ M = kron1 r s Z} ?_ ?_ d _ _ (fun P hP => ?_)
      fun P => ?_,
    fischer hι hinj {M | ∃ Z, IsPC Z ∧ M = kron2 p q Z} ?_ ?_ d _ _ (fun P hP => ?_)
      fun P => ?_,
    fischer hι hinj {M | (∃ Z, IsPC Z ∧ M = kron1 r s Z) ∨ ∃ Z, IsPC Z ∧ M = kron2 p q Z}
      ?_ ?_ d _ _ (fun P hP => ?_) fun P => ?_⟩
  · rintro _ ⟨Z, hZ, rfl⟩
    exact odd_kron1 hZ
  · rintro _ ⟨Z, hZ, rfl⟩
    exact ⟨_, ⟨_, isPC_conjTranspose hZ, rfl⟩, lineKroneckerLeftMatrix_conjTranspose Z⟩
  · exact fun Z hZ => hP _ ⟨Z, hZ, rfl⟩
  · constructor
    · rintro ⟨Q, hQ, Z, hZ, rfl⟩
      exact ⟨Q, hQ, _, ⟨Z, hZ, rfl⟩, rfl⟩
    · rintro ⟨Q, hQ, _, ⟨Z, hZ, rfl⟩, rfl⟩
      exact ⟨Q, hQ, Z, hZ, rfl⟩
  · rintro _ ⟨Z, hZ, rfl⟩
    exact odd_kron2 hZ
  · rintro _ ⟨Z, hZ, rfl⟩
    exact ⟨_, ⟨_, isPC_conjTranspose hZ, rfl⟩, lineKroneckerRightMatrix_conjTranspose Z⟩
  · exact fun Z hZ => hP _ ⟨Z, hZ, rfl⟩
  · constructor
    · rintro ⟨Q, hQ, Z, hZ, rfl⟩
      exact ⟨Q, hQ, _, ⟨Z, hZ, rfl⟩, rfl⟩
    · rintro ⟨Q, hQ, _, ⟨Z, hZ, rfl⟩, rfl⟩
      exact ⟨Q, hQ, Z, hZ, rfl⟩
  · rintro _ (⟨Z, hZ, rfl⟩ | ⟨Z, hZ, rfl⟩)
    exacts [odd_kron1 hZ, odd_kron2 hZ]
  · rintro _ (⟨Z, hZ, rfl⟩ | ⟨Z, hZ, rfl⟩)
    exacts [⟨_, .inl ⟨_, isPC_conjTranspose hZ, rfl⟩, lineKroneckerLeftMatrix_conjTranspose Z⟩,
      ⟨_, .inr ⟨_, isPC_conjTranspose hZ, rfl⟩, lineKroneckerRightMatrix_conjTranspose Z⟩]
  · exact ⟨fun Z hZ => hP _ (.inl ⟨Z, hZ, rfl⟩), fun Z hZ => hP _ (.inr ⟨Z, hZ, rfl⟩)⟩
  · constructor
    · rintro ⟨Q, hQ, ⟨Z, hZ, rfl⟩ | ⟨Z, hZ, rfl⟩⟩
      exacts [⟨Q, hQ, _, .inl ⟨Z, hZ, rfl⟩, rfl⟩, ⟨Q, hQ, _, .inr ⟨Z, hZ, rfl⟩, rfl⟩]
    · rintro ⟨Q, hQ, _, ⟨Z, hZ, rfl⟩ | ⟨Z, hZ, rfl⟩, rfl⟩
      exacts [⟨Q, hQ, .inl ⟨Z, hZ, rfl⟩⟩, ⟨Q, hQ, .inr ⟨Z, hZ, rfl⟩⟩]
end GlobalTheory.FischerParts
end
end
section
noncomputable section
namespace GlobalTheory.FockDeg
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial Matrix
section Lines
variable {p q r s : ℕ}
theorem downOp_apply (M : Matrix (Ln p q r s) (Ln p q r s) ℂ) (P : Pol p q r s) :
    downOp M P = ∑ l, ∑ l', (if linePos l then 0 else -M l l') • pderiv l (pderiv l' P) := by
  simp only [downOp, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl
end Lines
end GlobalTheory.FockDeg
end
end
section
noncomputable section
namespace GlobalTheory.FockDeg
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial Matrix
section General
variable {σ : Type}
theorem pderiv_eq_zero_of_deg_zero {P : MvPolynomial σ ℂ} (h : P.IsHomogeneous 0) (i : σ) :
    pderiv i P = 0 := by
  have h0 : P.totalDegree = 0 := Nat.le_zero.mp h.totalDegree_le
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, pderiv_C]
end General
end GlobalTheory.FockDeg
end
end
section
noncomputable section
namespace GlobalTheory.FockDeg
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial Matrix
section Lines
variable {p q r s : ℕ}
theorem downOp_low (M : Matrix (Ln p q r s) (Ln p q r s) ℂ) (d : ℕ) (P : Pol p q r s) (hd : d < 2)
    (hP : P ∈ homog (Ix p q × Ix r s) d) : downOp M P = 0 := by
  rw [downOp_apply]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' _ => ?_
  have := IsHomogeneous.pderiv (i := l') hP
  rw [show d - 1 = 0 by omega] at this
  rw [pderiv_eq_zero_of_deg_zero this, smul_zero]
end Lines
end GlobalTheory.FockDeg
end
end
section
noncomputable section
namespace GlobalTheory.FockDeg
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial Matrix
section Lines
variable {p q r s : ℕ}
theorem fockAct1_eq (Z : Mat p q) : fockAct1 p q r s Z = omAct p q r s (kr1 r s Z) := rfl
end Lines
end GlobalTheory.FockDeg
end
end
section
noncomputable section
namespace GlobalTheory.FockDeg
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial Matrix
section Lines
variable {p q r s : ℕ}
theorem linePos_eq_iff_fst (a b : Ix p q) (c : Ix r s) :
    linePos ((a, c) : Ln p q r s) = linePos ((b, c) : Ln p q r s) ↔ sameBlock a b := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> simp [linePos, sameBlock]
end Lines
end GlobalTheory.FockDeg
end
end
section
noncomputable section
namespace GlobalTheory.FockDeg
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial Matrix
section Lines
variable {p q r s : ℕ}
theorem lineMatrixKroneckerLeftFactor_eq_zero_of_isPC {Z : Mat p q} (hZ : IsPC Z) (l l' : Ln p q r s) (h : linePos l = linePos l') :
    kr1 r s Z l l' = 0 := by
  obtain ⟨a, c⟩ := l
  obtain ⟨b, d⟩ := l'
  by_cases e : c = d
  · subst e; simp [kr1, hZ a b ((linePos_eq_iff_fst a b c).mp h)]
  · simp [kr1, e]
end Lines
end GlobalTheory.FockDeg
end
end
section
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial GlobalTheory.FockDeg
namespace GlobalTheory.FockAlg.HarmLift
variable {p q r s : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
theorem minusPart_low {Z : Mat p q} (hZ : IsPC Z) {d : ℕ} (hd : d < 2) {Q : Pol p q r s}
    (hQ : Q ∈ homog (Ix p q × Ix r s) d) : minusPart (fockAct1 p q r s Z) Q = 0 := by
  rw [fockAct1_eq, minusPart_omAct (lineMatrixKroneckerLeftFactor_eq_zero_of_isPC hZ)]
  exact downOp_low _ d Q hd hQ
end GlobalTheory.FockAlg.HarmLift
end
end
section
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial GlobalTheory.FockDeg
namespace GlobalTheory.FockAlg.HarmLift
variable {p q r s : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
theorem minusPart_mem {Z : Mat p q} (hZ : IsPC Z) {d : ℕ} {Q : Pol p q r s}
    (hQ : Q ∈ homog (Ix p q × Ix r s) d) :
    minusPart (fockAct1 p q r s Z) Q ∈ homog (Ix p q × Ix r s) (d - 2) := by
  rw [fockAct1_eq, minusPart_omAct (lineMatrixKroneckerLeftFactor_eq_zero_of_isPC hZ)]
  exact downOp_mem _ d Q hQ
end GlobalTheory.FockAlg.HarmLift
end
end
section
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial GlobalTheory.FockDeg
namespace GlobalTheory.FockAlg.HarmLift
variable {p q r s : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
theorem plusPart_eq_sub {Z : Mat p q} (hZ : IsPC Z) (Q : Pol p q r s) :
    plusPart (fockAct1 p q r s Z) Q = fockAct1 p q r s Z Q - minusPart (fockAct1 p q r s Z) Q := by
  rw [fockAct1_eq, omAct_eq_parts (lineMatrixKroneckerLeftFactor_eq_zero_of_isPC hZ) Q, add_sub_cancel_right]
end GlobalTheory.FockAlg.HarmLift
end
end
section
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
namespace GlobalTheory.FockAlg.HarmStable
section General
variable {σ : Type}
theorem mem_lowKer {ι : Type} {A : ι → Module.End ℂ (MvPolynomial σ ℂ)} {c : ι → Prop}
    {P : MvPolynomial σ ℂ} : P ∈ lowKer A c ↔
      ∀ Z, c Z → ∀ d, homogeneousComponent d (A Z (homogeneousComponent (d + 2) P)) = 0 := by
  simp [lowKer, Submodule.mem_iInf]
end General
end GlobalTheory.FockAlg.HarmStable
end
end
section
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
namespace GlobalTheory.FockAlg.HarmStable
section General
variable {σ : Type}
theorem hc_hc (d e : ℕ) (P : MvPolynomial σ ℂ) :
    homogeneousComponent d (homogeneousComponent e P) =
      if d = e then homogeneousComponent e P else 0 :=
  homogeneousComponent_of_mem (homogeneousComponent_mem e P)
end General
end GlobalTheory.FockAlg.HarmStable
end
end
section
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
namespace GlobalTheory.FockAlg.HarmStable
section General
variable {σ : Type}
theorem minusPart_eq_zero_iff (A : Module.End ℂ (MvPolynomial σ ℂ)) (P : MvPolynomial σ ℂ) :
    minusPart A P = 0 ↔
      ∀ d, homogeneousComponent d (A (homogeneousComponent (d + 2) P)) = 0 := by
  constructor
  · intro h d
    have hfin : (Function.support fun e : ℕ =>
        homogeneousComponent e (A (homogeneousComponent (e + 2) P))) ⊆
        ((Finset.range (P.totalDegree + 1) ∪ {d} : Finset ℕ) : Set ℕ) := by
      intro e he
      by_contra hne
      apply he
      have : P.totalDegree < e + 2 := by
        simp only [Finset.coe_union, Finset.coe_range, Set.mem_union, Set.mem_Iio, not_or] at hne
        omega
      simp [homogeneousComponent_eq_zero _ _ this]
    rw [minusPart, finsum_eq_sum_of_support_subset _ hfin] at h
    have h2 := congrArg (homogeneousComponent d) h
    rw [map_sum, map_zero] at h2
    simp only [hc_hc] at h2
    rw [Finset.sum_ite_eq] at h2
    simpa using h2
  · intro h
    rw [minusPart]
    simp [h]
end General
end GlobalTheory.FockAlg.HarmStable
end
end
section
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
namespace GlobalTheory.FockAlg.HarmStable
section General
variable {σ : Type}
theorem coe_lowKer {ι : Type} (A : ι → Module.End ℂ (MvPolynomial σ ℂ)) (c : ι → Prop) :
    (lowKer A c : Set (MvPolynomial σ ℂ)) = {P | ∀ Z, c Z → minusPart (A Z) P = 0} := by
  ext P
  simp only [SetLike.mem_coe, mem_lowKer, Set.mem_setOf_eq, minusPart_eq_zero_iff]
end General
end GlobalTheory.FockAlg.HarmStable
end
end
section
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
namespace GlobalTheory.FockAlg.HarmStable
variable {p q r s : ℕ}
theorem coe_fockHarmonicsSecondMemberSubmodule : (sub2 p q r s : Set (Pol p q r s)) = harm2 p q r s := coe_lowKer _ _
end GlobalTheory.FockAlg.HarmStable
end
end
section
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial GlobalTheory.FockDeg
namespace GlobalTheory.FockAlg.HarmLift
variable {p q r s : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
theorem span_harm2 : Submodule.span ℂ (harm2 p q r s) = HarmStable.sub2 p q r s := by
  rw [← HarmStable.coe_fockHarmonicsSecondMemberSubmodule, Submodule.span_eq]
end GlobalTheory.FockAlg.HarmLift
end
end
section
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial GlobalTheory.FockDeg
namespace GlobalTheory.FockAlg.HarmLift
variable {p q r s : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
theorem homog_le (pr : Pol p q r s →ₗ[ℂ] W)
    (hpr : ∀ Z : Mat p q, IsPC Z → ∀ f, pr (fockAct1 p q r s Z f) = 0) (d : ℕ) :
    homog (Ix p q × Ix r s) d ≤ HarmStable.sub2 p q r s ⊔ LinearMap.ker pr := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.lt_or_ge d 2 with hd | hd
    · intro f hf
      refine Submodule.mem_sup_left ?_
      rw [← SetLike.mem_coe, HarmStable.coe_fockHarmonicsSecondMemberSubmodule]
      exact fun Z hZ => minusPart_low hZ hd hf
    · obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
      rw [(GlobalTheory.FischerParts.fischer_parts p q r s n).1, span_harm2]
      refine sup_le (inf_le_right.trans le_sup_left) (Submodule.span_le.2 ?_)
      rintro _ ⟨Q, hQ, Z, hZ, rfl⟩
      rw [SetLike.mem_coe, plusPart_eq_sub hZ]
      refine Submodule.sub_mem _ (Submodule.mem_sup_right (hpr Z hZ Q)) ?_
      exact ih (n - 2) (by omega) (minusPart_mem hZ hQ)
end GlobalTheory.FockAlg.HarmLift
end
end
section
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial GlobalTheory.FockDeg
namespace GlobalTheory.FockAlg.HarmLift
variable {p q r s : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
end GlobalTheory.FockAlg.HarmLift
end
end
section
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
namespace GlobalTheory.HoweR
end GlobalTheory.HoweR
end
end
section
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
namespace GlobalTheory.HoweR
end GlobalTheory.HoweR
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000
theorem solution : ∀ (P Q R S : ℕ) (x : ℂ), Submodule.span ℂ (harm2 P Q R S) ⊔ coinv P Q R S x = ⊤ := by
  first | exact @GlobalTheory.HoweR.span_harm2_sup_coinv_eq_univ | exact GlobalTheory.HoweR.span_harm2_sup_coinv_eq_univ | (intros; apply GlobalTheory.HoweR.span_harm2_sup_coinv_eq_univ <;> assumption)
