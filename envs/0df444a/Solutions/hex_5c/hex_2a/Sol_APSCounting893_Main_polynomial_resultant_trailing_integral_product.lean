-- Prove2me | solution 1 for APSCounting893.Main.polynomial_resultant_trailing_integral_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:34:32.034327+00:00
-- url     : https://prove2.me/submissions/fa152849-9b4f-4f0f-879a-89c919568b2c

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Theorems.hex_5e.hex_44.Thm_APSCounting893_Main_algebraic_laurent_multivariate_trailing_product
import Theorems.hex_7d.hex_77.Thm_APSCounting893_Main_normalized_quadratic_integral_product
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma resultant_map_any_ring {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) R) :
    φ (homogeneousResultant d G)=homogeneousResultant d (fun i => MvPolynomial.map φ (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hcast : φ.comp (Int.castRingHom R)=Int.castRingHom S := by ext z; simp
  rw [hcast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl
lemma finite_field_lifted_resultant_proof
    (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
    (g : Polynomial ℤ) (hMonic : g.Monic)
    (hLift : g.map (Int.castRingHom (ZMod p))=f)
    (n : ℕ) (d : Fin n → ℕ)
    (G : Fin n → MvPolynomial (Fin n) (Polynomial ℤ)) :
    let κ : Polynomial ℤ →+* AdjoinRoot f :=
      Polynomial.eval₂RingHom (Int.castRingHom (AdjoinRoot f)) (AdjoinRoot.root f)
    κ ((homogeneousResultant d G) %ₘ g)=
      homogeneousResultant d (fun i => MvPolynomial.map κ (G i)) ∧
      ((homogeneousResultant d G) %ₘ g).natDegree<g.natDegree := by
  classical
  dsimp only
  let κ : Polynomial ℤ →+* (AdjoinRoot f) :=
    Polynomial.eval₂RingHom (Int.castRingHom (AdjoinRoot f)) (AdjoinRoot.root f)
  have hComposition : (AdjoinRoot.of f).comp
      (Int.castRingHom (ZMod p))=Int.castRingHom (AdjoinRoot f) := by
    ext z
    simp
  have hgRoot : Polynomial.eval₂ (Int.castRingHom (AdjoinRoot f)) (AdjoinRoot.root f) g=0 := by
    rw [←hComposition,←Polynomial.eval₂_map,hLift]
    exact AdjoinRoot.eval₂_root f
  have hRemainder := Polynomial.eval₂_modByMonic_eq_self_of_root
    (p:=homogeneousResultant d G) hgRoot
  refine ⟨hRemainder.trans (resultant_map_any_ring κ d G),?_⟩
  apply Polynomial.natDegree_modByMonic_lt _ hMonic
  intro hgOne
  rw [hgOne,Polynomial.map_one] at hLift
  apply hf.not_isUnit
  rw [←hLift]
  exact isUnit_one
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def polynomialResultant {K σ : Type} [CommRing K] {n : ℕ}
    (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin (n+1)) (Polynomial K))
    (H : MvPolynomial (Fin (n+1)) (MvPolynomial σ K)) : Polynomial (MvPolynomial σ K) :=
  homogeneousResultant (Fin.lastCases 2 d)
    (Fin.lastCases (MvPolynomial.map Polynomial.C H)
      (fun i => MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C : K →+* MvPolynomial σ K)) (G i)))

lemma polynomial_resultant_evaluation {K E σ : Type} [CommRing K] [CommRing E] {n : ℕ}
    (f : K →+* E) (t : E) (d : Fin n → ℕ)
    (G : Fin n → MvPolynomial (Fin (n+1)) (Polynomial K))
    (H : MvPolynomial (Fin (n+1)) (MvPolynomial σ K)) :
    Polynomial.eval₂ (MvPolynomial.map f) (MvPolynomial.C t) (polynomialResultant d G H) =
      homogeneousResultant (Fin.lastCases 2 d)
        (Fin.lastCases (MvPolynomial.map (MvPolynomial.map f) H)
          (fun i => MvPolynomial.map (MvPolynomial.C : E →+* MvPolynomial σ E)
            (MvPolynomial.map (Polynomial.eval₂RingHom f t) (G i)))) := by
  let φ : Polynomial (MvPolynomial σ K) →+* MvPolynomial σ E :=
    Polynomial.eval₂RingHom (MvPolynomial.map f) (MvPolynomial.C t)
  have hC : φ.comp Polynomial.C = MvPolynomial.map f := by
    apply RingHom.ext
    intro p
    exact Polynomial.eval₂_C _ _
  have hP : φ.comp (Polynomial.mapRingHom (MvPolynomial.C : K →+* MvPolynomial σ K)) =
      (MvPolynomial.C : E →+* MvPolynomial σ E).comp (Polynomial.eval₂RingHom f t) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change Polynomial.eval₂ (MvPolynomial.map f) (MvPolynomial.C t)
        (Polynomial.map (MvPolynomial.C : K →+* MvPolynomial σ K) (Polynomial.C c)) =
        MvPolynomial.C (f c)
      rw [Polynomial.map_C, Polynomial.eval₂_C, MvPolynomial.map_C]
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      change Polynomial.eval₂ (MvPolynomial.map f) (MvPolynomial.C t)
        (Polynomial.map (MvPolynomial.C : K →+* MvPolynomial σ K) Polynomial.X) = MvPolynomial.C t
      rw [Polynomial.map_X, Polynomial.eval₂_X]
  change φ (homogeneousResultant (Fin.lastCases 2 d) _) = _
  rw [resultant_map_any_ring]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last, MvPolynomial.map_map, hC]
  · simp only [Fin.lastCases_castSucc, MvPolynomial.map_map, hP]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def integralAuxiliaryEvaluation {K σ : Type} [Field K]
    (D : LaurentValuationData K) {n : ℕ} (Q : Fin n → D.ring)
    (H : MvPolynomial (Fin n) (MvPolynomial σ K)) : MvPolynomial σ D.ring :=
  MvPolynomial.eval₂ (MvPolynomial.map D.coefficient) (fun j => MvPolynomial.C (Q j)) H

lemma integral_auxiliary_evaluation_underlying {K σ : Type} [Field K]
    (D : LaurentValuationData K) {n : ℕ} (Q : Fin n → D.ring)
    (H : MvPolynomial (Fin n) (MvPolynomial σ K)) :
    MvPolynomial.map D.ring.subtype (integralAuxiliaryEvaluation D Q H) =
      MvPolynomial.eval (fun j => MvPolynomial.C (Q j).val)
        (MvPolynomial.map (MvPolynomial.map (LaurentValuationData.constantEmbedding K)) H) := by
  unfold integralAuxiliaryEvaluation
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval_map]
  have hC : (MvPolynomial.map D.ring.subtype : MvPolynomial σ D.ring →+*
      MvPolynomial σ (AlgebraicLaurentField K)).comp (MvPolynomial.map D.coefficient) =
      MvPolynomial.map (LaurentValuationData.constantEmbedding K) := by
    apply RingHom.ext
    intro p
    rw [RingHom.comp_apply, MvPolynomial.map_map]
    rfl
  rw [hC]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext j
  exact MvPolynomial.map_C _ _

lemma integral_auxiliary_evaluation_residue {K σ : Type} [Field K]
    (D : LaurentValuationData K) {n : ℕ} (Q : Fin n → D.ring)
    (H : MvPolynomial (Fin n) (MvPolynomial σ K)) :
    MvPolynomial.map D.residue (integralAuxiliaryEvaluation D Q H) =
      MvPolynomial.eval (fun j => MvPolynomial.C (D.residue (Q j))) H := by
  unfold integralAuxiliaryEvaluation
  rw [MvPolynomial.eval₂_comp_left]
  have hC : (MvPolynomial.map D.residue : MvPolynomial σ D.ring →+*
      MvPolynomial σ K).comp (MvPolynomial.map D.coefficient) =
      RingHom.id (MvPolynomial σ K) := by
    apply RingHom.ext
    intro p
    rw [RingHom.comp_apply, MvPolynomial.map_map]
    have hRC : D.residue.comp D.coefficient = RingHom.id K := RingHom.ext D.residue_coefficient
    rw [hRC, MvPolynomial.map_id]
    rfl
  rw [hC]
  change MvPolynomial.eval₂ (RingHom.id (MvPolynomial σ K)) _ H = _
  congr 1
  funext j
  exact MvPolynomial.map_C _ _
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma polynomial_resultant_trailing_integral_product_proof (K : Type) [Field K] [IsAlgClosed K] :
    ∃ D : LaurentValuationData K,
      ∀ (σ : Type) (n : ℕ) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
        (G : Fin n → MvPolynomial (Fin (n+1)) (Polynomial K))
        (hG : ∀ i, (G i).IsHomogeneous (d i))
        (H : MvPolynomial (Fin (n+1)) (MvPolynomial σ K)) (hH : H.IsHomogeneous 2)
        (hAvoid : ∀ z : Fin (n+1) → K, z ≠ 0 →
          MvPolynomial.eval (fun j => MvPolynomial.C (z j)) H ≠ 0),
      let Gt : Fin n → MvPolynomial (Fin (n+1)) (AlgebraicLaurentField K) := fun i =>
        MvPolynomial.map (Polynomial.eval₂RingHom (LaurentValuationData.constantEmbedding K)
          D.parameter.val) (G i)
      ∀ (hnoInf : ∀ z : Fin (n+1) → AlgebraicLaurentField K, z 0 = 0 →
          (∀ i, MvPolynomial.eval z (Gt i) = 0) → z = 0)
        (S : Finset (Fin n → AlgebraicLaurentField K))
        (hS : (S : Set _) = {x | ∀ i, MvPolynomial.eval (Fin.cons 1 x) (Gt i) = 0}),
      ∃ (μ : (Fin n → AlgebraicLaurentField K) → ℕ)
        (Q : (Fin n → AlgebraicLaurentField K) → Fin (n+1) → D.ring)
        (a : K), a ≠ 0 ∧ (∀ x ∈ S, 0 < μ x) ∧
        (∀ x, ∃ j, Q x j = 1) ∧
        (∀ x, ∃ b : AlgebraicLaurentField K, b ≠ 0 ∧
          ∀ j, (Q x j).val = b * ((Fin.cons 1 x : Fin (n+1) → AlgebraicLaurentField K) j)) ∧
        (polynomialResultant d G H).trailingCoeff = (MvPolynomial.C a : MvPolynomial σ K) * ∏ x ∈ S,
          (MvPolynomial.eval (fun j => MvPolynomial.C (D.residue (Q x j))) H) ^ μ x := by
  classical
  obtain ⟨D, hTC⟩ := algebraic_laurent_multivariate_trailing_product K
  refine ⟨D, ?_⟩
  intro σ n d hd G hG H hH hAvoid
  intro Gt hnoInf S hS
  let E := AlgebraicLaurentField K
  let α : Polynomial K →+* E :=
    Polynomial.eval₂RingHom (LaurentValuationData.constantEmbedding K) D.parameter.val
  obtain ⟨μ, Q, c, hc, hμ, hUnit, hQ, hProduct⟩ :=
    normalized_quadratic_integral_product K D n d hd Gt (fun i => (hG i).map α) hnoInf S hS
  let Ht : MvPolynomial (Fin (n+1)) (MvPolynomial σ E) :=
    MvPolynomial.map (MvPolynomial.map (LaurentValuationData.constantEmbedding K)) H
  let g : (Fin n → E) → MvPolynomial σ D.ring := fun x => integralAuxiliaryEvaluation D (Q x) H
  have hgRes (x : Fin n → E) : MvPolynomial.map D.residue (g x) =
      MvPolynomial.eval (fun j => MvPolynomial.C (D.residue (Q x j))) H :=
    integral_auxiliary_evaluation_residue D (Q x) H
  have hNonzero : ∀ x ∈ S, MvPolynomial.map D.residue (g x) ≠ 0 := by
    intro x hx
    rw [hgRes]
    apply hAvoid
    intro hzero
    obtain ⟨j, hj⟩ := hUnit x
    have hh := congrFun hzero j
    rw [hj, map_one] at hh
    exact one_ne_zero hh
  have hEval (x : Fin n → E) : MvPolynomial.eval (fun j => MvPolynomial.C (Q x j).val) Ht =
      MvPolynomial.map D.ring.subtype (g x) :=
    (integral_auxiliary_evaluation_underlying D (Q x) H).symm
  have hActual := hProduct (MvPolynomial σ E) Ht (hH.map (MvPolynomial.map (LaurentValuationData.constantEmbedding K)))
  rw [MvPolynomial.algebraMap_eq] at hActual
  have hNat := polynomial_resultant_evaluation (LaurentValuationData.constantEmbedding K)
    D.parameter.val d G H
  have hFactor : Polynomial.eval₂ (MvPolynomial.map (LaurentValuationData.constantEmbedding K))
      (MvPolynomial.C D.parameter.val) (polynomialResultant d G H) =
      MvPolynomial.C c * ∏ x ∈ S, (MvPolynomial.map D.ring.subtype (g x)) ^ μ x := by
    rw [hNat]
    simpa only [hEval] using hActual
  obtain ⟨a, ha, hTrailing⟩ := hTC σ (Fin n → E) (polynomialResultant d G H) c hc S g μ hNonzero hFactor
  refine ⟨μ, Q, a, ha, hμ, hUnit, hQ, ?_⟩
  rw [hTrailing]
  congr 1
  apply Finset.prod_congr rfl
  intro x hx
  rw [hgRes]
end APSCounting893.Main
end Component_3

open APSCounting893.Main
set_option maxHeartbeats 100000
theorem solution (K : Type) [Field K] [IsAlgClosed K] :
    ∃ D : LaurentValuationData K,
      ∀ (σ : Type) (n : ℕ) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
        (G : Fin n → MvPolynomial (Fin (n+1)) (Polynomial K))
        (hG : ∀ i, (G i).IsHomogeneous (d i))
        (H : MvPolynomial (Fin (n+1)) (MvPolynomial σ K)) (hH : H.IsHomogeneous 2)
        (hAvoid : ∀ z : Fin (n+1) → K, z ≠ 0 →
          MvPolynomial.eval (fun j => MvPolynomial.C (z j)) H ≠ 0),
      let Gt : Fin n → MvPolynomial (Fin (n+1)) (AlgebraicLaurentField K) := fun i =>
        MvPolynomial.map (Polynomial.eval₂RingHom (LaurentValuationData.constantEmbedding K)
          D.parameter.val) (G i)
      ∀ (hnoInf : ∀ z : Fin (n+1) → AlgebraicLaurentField K, z 0 = 0 →
          (∀ i, MvPolynomial.eval z (Gt i) = 0) → z = 0)
        (S : Finset (Fin n → AlgebraicLaurentField K))
        (hS : (S : Set _) = {x | ∀ i, MvPolynomial.eval (Fin.cons 1 x) (Gt i) = 0}),
      ∃ (μ : (Fin n → AlgebraicLaurentField K) → ℕ)
        (Q : (Fin n → AlgebraicLaurentField K) → Fin (n+1) → D.ring)
        (a : K), a ≠ 0 ∧ (∀ x ∈ S, 0 < μ x) ∧
        (∀ x, ∃ j, Q x j = 1) ∧
        (∀ x, ∃ b : AlgebraicLaurentField K, b ≠ 0 ∧
          ∀ j, (Q x j).val = b * ((Fin.cons 1 x : Fin (n+1) → AlgebraicLaurentField K) j)) ∧
        (homogeneousResultant (Fin.lastCases 2 d)
          (Fin.lastCases (MvPolynomial.map
            (Polynomial.C : MvPolynomial σ K →+* Polynomial (MvPolynomial σ K)) H)
            (fun i => MvPolynomial.map (Polynomial.mapRingHom
              (MvPolynomial.C : K →+* MvPolynomial σ K)) (G i)))).trailingCoeff = (MvPolynomial.C a : MvPolynomial σ K) * ∏ x ∈ S,
          (MvPolynomial.eval (fun j => MvPolynomial.C (D.residue (Q x j))) H) ^ μ x := by
  exact polynomial_resultant_trailing_integral_product_proof K

