-- Prove2me | solution 1 for ProperEqExtensive.L54.uvec_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:17:33.143821+00:00
-- url     : https://prove2.me/submissions/5b1e64a9-c7f1-4d03-81a8-11102e429584

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.L54

open ProperEqExtensive MvPolynomial

theorem uvp_aux (Γ : EFG) (i : Fin Γ.n) (L : List (EFGTerm Γ.n Γ.T)) :
    ∃ p : MvPolynomial (Σ j : Fin Γ.n, Fin (Γ.T j).m) ℚ,
      p.totalDegree ≤ Γ.n - 1 ∧ (∀ v ∈ p.vars, v.1 ≠ i) ∧
      ∀ x : Γ.Profile, MvPolynomial.aeval (fun v : (Σ j : Fin Γ.n, Fin (Γ.T j).m) => x v.1 v.2) p =
        (L.map (fun t => (t.pay i : ℝ) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j))).sum := by
  classical
  induction L with
  | nil => exact ⟨0, by simp, by simp [vars_0], fun x => by simp⟩
  | cons t L ih =>
    obtain ⟨p, hdeg, hvars, heval⟩ := ih
    let q : MvPolynomial (Σ j : Fin Γ.n, Fin (Γ.T j).m) ℚ :=
      C (t.pay i) * ∏ j ∈ Finset.univ.erase i, X ⟨j, t.seq j⟩
    have hqdeg : q.totalDegree ≤ Γ.n - 1 := by
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans (le_of_eq ?_)
      calc ∑ j ∈ Finset.univ.erase i, (X (⟨j, t.seq j⟩ : Σ j : Fin Γ.n, Fin (Γ.T j).m) :
              MvPolynomial _ ℚ).totalDegree
          = ∑ j ∈ Finset.univ.erase i, 1 := Finset.sum_congr rfl fun j _ => totalDegree_X _
        _ = Γ.n - 1 := by simp [Finset.card_erase_of_mem]
    have hqvars : ∀ v ∈ q.vars, v.1 ≠ i := by
      intro v hv
      have h1 := vars_mul _ _ hv
      rw [vars_C, Finset.empty_union] at h1
      have h2 := vars_prod _ h1
      rw [Finset.mem_biUnion] at h2
      obtain ⟨j, hj, hvj⟩ := h2
      rw [vars_X, Finset.mem_singleton] at hvj
      subst hvj
      exact Finset.ne_of_mem_erase hj
    refine ⟨q + p, (totalDegree_add _ _).trans (max_le hqdeg hdeg), fun v hv => ?_, fun x => ?_⟩
    · rcases Finset.mem_union.1 (vars_add_subset _ _ hv) with h | h
      · exact hqvars v h
      · exact hvars v h
    · rw [map_add, heval, List.map_cons, List.sum_cons]
      congr 1
      simp [q, map_prod]

theorem uvec_poly' (Γ : EFG) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    ∃ p : MvPolynomial (Σ j : Fin Γ.n, Fin (Γ.T j).m) ℚ,
      p.totalDegree ≤ Γ.n - 1 ∧ (∀ v ∈ p.vars, v.1 ≠ i) ∧
      ∀ x : Γ.Profile, MvPolynomial.aeval (fun v : (Σ j : Fin Γ.n, Fin (Γ.T j).m) => x v.1 v.2) p =
        Γ.uvec i x σ := by
  obtain ⟨p, h1, h2, h3⟩ := uvp_aux Γ i (Γ.terms.filter (fun t => t.seq i = σ))
  exact ⟨p, h1, h2, fun x => by rw [h3]; rfl⟩

end ProperEqExtensive.L54

open ProperEqExtensive in
theorem solution (Γ : EFG) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    ∃ p : MvPolynomial (Σ j : Fin Γ.n, Fin (Γ.T j).m) ℚ,
      p.totalDegree ≤ Γ.n - 1 ∧ (∀ v ∈ p.vars, v.1 ≠ i) ∧
      ∀ x : Γ.Profile, MvPolynomial.aeval (fun v : (Σ j : Fin Γ.n, Fin (Γ.T j).m) => x v.1 v.2) p =
        Γ.uvec i x σ :=
  ProperEqExtensive.L54.uvec_poly' Γ i σ
