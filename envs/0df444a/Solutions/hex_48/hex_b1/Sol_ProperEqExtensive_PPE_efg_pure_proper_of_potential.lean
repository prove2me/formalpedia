-- Prove2me | solution 1 for ProperEqExtensive.PPE.efg_pure_proper_of_potential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:54:58.97867+00:00
-- url     : https://prove2.me/submissions/fc2faf23-06a5-4d23-ab16-c05ac653dba0

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_ef.hex_5c.Thm_ProperEqExtensive_PPE_pure_proper_of_potential
import Theorems.hex_92.hex_c7.Thm_ProperEqExtensive_T57_exists_nfProperEq

namespace ProperEqExtensive.PPE

open ProperEqExtensive NFGame Classical

theorem efg_pure_nonempty (Γ : EFG) (i : Fin Γ.n) : Nonempty (↥((Γ.T i).pure)) := by
  obtain ⟨x, π, hπ, -⟩ := ProperEqExtensive.T57.exists_nfProperEq Γ
  obtain ⟨πt, εt, -, -, -, hp⟩ := hπ
  have h := ((hp 0 i).1).2
  by_contra hne
  rw [not_nonempty_iff] at hne
  haveI : IsEmpty ↥(Γ.toVGame.V i) := hne
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h
  exact zero_ne_one h

theorem efg_pure_proper_of_potential' (Γ : EFG) (hpot : Γ.IsPotential) :
    ∃ s : ∀ i, ↥((Γ.T i).pure), Γ.IsNFProperEqPoint (fun i => (s i : Fin (Γ.T i).m → ℝ)) := by
  have : ∀ i, Nonempty ↥(Γ.toVGame.V i) := efg_pure_nonempty Γ
  obtain ⟨s, hs⟩ := pure_proper_of_potential Γ.toVGame.toNF (by
    obtain ⟨Φ, hΦ⟩ := hpot
    have hdec : (fun a b => Classical.propDecidable (a = b)) = instDecidableEqFin Γ.n := by
      funext x y; exact Subsingleton.elim _ _
    refine ⟨Φ, fun i s a => ?_⟩
    rw [hdec]; exact hΦ i s a)
  refine ⟨s, fun i => pureMixed (s i), hs, fun i => ?_⟩
  unfold VGame.expect pureMixed
  rw [Finset.sum_eq_single (s i)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

end ProperEqExtensive.PPE

open ProperEqExtensive in
theorem solution (Γ : EFG) (hpot : Γ.IsPotential) :
    ∃ s : ∀ i, ↥((Γ.T i).pure), Γ.IsNFProperEqPoint (fun i => (s i : Fin (Γ.T i).m → ℝ)) :=
  ProperEqExtensive.PPE.efg_pure_proper_of_potential' Γ hpot
