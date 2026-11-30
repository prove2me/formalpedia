-- Prove2me | solution 1 for APSCounting893.Main.laurent_monic_residue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:45:12.326892+00:00
-- url     : https://prove2.me/submissions/37434ae2-bf4f-48b2-91a9-af492f285082

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Valuation.LocalSubring
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma valuation_subring_mem_of_monic_eval_mem {K : Type} [Field K]
    (V : ValuationSubring K) (p : Polynomial K) (hp : p.Monic)
    (hDegree : 0 < p.natDegree) (hCoefficients : ∀ i,p.coeff i∈V)
    (z : K) (hEval : p.eval z∈V) : z∈V := by
  classical
  let q := p-Polynomial.C (p.eval z)
  have hQ : q.Monic := hp.sub_of_left
    ((Polynomial.degree_C_le : (Polynomial.C (p.eval z)).degree ≤ 0).trans_lt
      (Polynomial.natDegree_pos_iff_degree_pos.mp hDegree))
  have hCoefficientsQ : ∀ i,q.coeff i∈V := by
    intro i
    simp only [q,Polynomial.coeff_sub]
    apply V.sub_mem (hCoefficients i)
    by_cases hi : i=0
    · subst i
      rw [Polynomial.coeff_C_zero]
      exact hEval
    · simp only [Polynomial.coeff_C,if_neg hi]
      exact V.zero_mem
  have hSubset : (↑q.coeffs : Set K) ⊆ V.toSubring := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
    exact hCoefficientsQ i
  letI : IsFractionRing V.toSubring K := inferInstanceAs (IsFractionRing V K)
  letI : IsIntegrallyClosed V.toSubring := inferInstance
  have hIntegral : IsIntegral V.toSubring z := by
    refine ⟨q.toSubring V.toSubring hSubset,(Polynomial.monic_toSubring _ _ _).mpr hQ,?_⟩
    change Polynomial.eval₂ V.toSubring.subtype z (q.toSubring V.toSubring hSubset)=0
    rw [←Polynomial.eval_map,Polynomial.map_toSubring]
    simp only [q,Polynomial.eval_sub,Polynomial.eval_C,sub_self]
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp hIntegral
  rw [←hu]
  exact u.property
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma laurent_monic_residue_proof {K : Type} [Field K]
    (D : LaurentValuationData K) (p : Polynomial D.ring) (hp : p.Monic)
    (hDegree : 0<p.natDegree) (z : AlgebraicLaurentField K)
    (hEval : 0<D.valuation (Polynomial.eval₂ D.ring.subtype z p)) :
    ∃ w : D.ring,w.val=z ∧ Polynomial.eval₂ D.residue (D.residue w) p=0 := by
  classical
  let q := p.map D.ring.subtype
  have hMonic : q.Monic := hp.map D.ring.subtype
  have hDegreeQ : 0<q.natDegree := by
    simpa only [q,Polynomial.natDegree_map_eq_of_injective (f:=D.ring.subtype) Subtype.val_injective p] using hDegree
  have hCoefficients : ∀ i,q.coeff i∈D.ring := by
    intro i
    rw [Polynomial.coeff_map]
    exact (p.coeff i).property
  have hEvalQ : q.eval z∈D.ring := by
    change 0≤D.valuation (q.eval z)
    rw [Polynomial.eval_map]
    exact le_of_lt hEval
  have hz : z∈D.ring :=
    valuation_subring_mem_of_monic_eval_mem D.ring q hMonic hDegreeQ hCoefficients z hEvalQ
  let w : D.ring := ⟨z,hz⟩
  refine ⟨w,rfl,?_⟩
  have hUnderlying : (p.eval w).val=Polynomial.eval₂ D.ring.subtype z p := by
    convert (Polynomial.hom_eval₂ (p:=p) (f:=RingHom.id D.ring)
      (g:=D.ring.subtype) w) using 1 <;> rfl
  have hPositive : 0<D.valuation (p.eval w).val := by
    rw [hUnderlying]
    exact hEval
  have hRes := (D.residue_positive (p.eval w)).mpr hPositive
  have hMap : D.residue (p.eval w)=Polynomial.eval₂ D.residue (D.residue w) p := by
    simpa only [Polynomial.eval₂_id,RingHom.comp_id] using
      (Polynomial.hom_eval₂ (p:=p) (f:=RingHom.id D.ring) (g:=D.residue) w)
  exact hMap.symm.trans hRes
end APSCounting893.Main
end Component_1

open APSCounting893.Main
theorem solution {K : Type} [Field K]
    (D : LaurentValuationData K) (p : Polynomial D.ring) (hp : p.Monic)
    (hDegree : 0<p.natDegree) (z : AlgebraicLaurentField K)
    (hEval : 0<D.valuation (Polynomial.eval₂ D.ring.subtype z p)) :
    ∃ w : D.ring,w.val=z ∧ Polynomial.eval₂ D.residue (D.residue w) p=0 := by
  exact APSCounting893.Main.laurent_monic_residue_proof D p hp hDegree z hEval
