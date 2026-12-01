-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.refutable_game_lower_bound_requires_non_sigma_graph
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:05:46.335997+00:00
-- url     : https://prove2.me/submissions/9491336b-6f39-4088-8e97-a762f6bf1e01

import Theorems.hex_ab.hex_87.Thm_StudentTeacher976_Adaptivity_refutable_presentation_iff_sigma_graph_complement
import Theorems.hex_60.hex_71.Thm_StudentTeacher976_Adaptivity_bounded_relation_positive_graph_certificates
import Theorems.hex_e1.hex_38.Thm_StudentTeacher976_Adaptivity_total_certified_refinement_resources

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.GraphLowerBoundObstruction
open QAdvFew.PoQOracle

theorem necessary (i : ℕ) (R : SearchRelation) (b : Polynomial ℕ)
    (htotal : ∀ x,∃ y,R x y) (hbound : ∀ x y,R x y → y.length ≤ b.eval x.length)
    (hco : ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)ᶜ∈StudentTeacher976.Adaptivity.Sigma (i+1))
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (hrpos : ∀ n,1 ≤ resource r n) (hqpos : ∀ n,1 ≤ resource q n)
    (hevent : ∃ N : ℕ,∀ n,N ≤ n → 2 ≤ resource r n)
    (hnot : R∉ST i r q) :
    ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)∉StudentTeacher976.Adaptivity.Sigma (i+1) := by
  intro hgraph
  obtain ⟨P⟩ := (refutable_presentation_iff_sigma_graph_complement i R b htotal hbound).mpr hco
  obtain ⟨c,V,heff,hrep⟩ := bounded_relation_positive_graph_certificates i R b hbound hgraph
  apply hnot
  apply total_certified_refinement_resources P c V heff ?_ ?_ r q hr hq hrpos hqpos hevent
  · intro x y z hz hv
    exact (hrep x y).mpr ⟨z,hz,hv⟩
  · intro x
    obtain ⟨y,hy⟩ := htotal x
    obtain ⟨z,hz,hv⟩ := (hrep x y).mp hy
    exact ⟨y,z,hz,hv⟩
end StudentTeacher976.Adaptivity.GraphLowerBoundObstruction
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (b : Polynomial ℕ)
    (htotal : ∀ x,∃ y,R x y) (hbound : ∀ x y,R x y → y.length ≤ b.eval x.length)
    (hco : ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)ᶜ∈StudentTeacher976.Adaptivity.Sigma (i+1))
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (hrpos : ∀ n,1 ≤ resource r n) (hqpos : ∀ n,1 ≤ resource q n)
    (hevent : ∃ N : ℕ,∀ n,N ≤ n → 2 ≤ resource r n)
    (hnot : R∉ST i r q) :
    ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)∉StudentTeacher976.Adaptivity.Sigma (i+1) := GraphLowerBoundObstruction.necessary i R b htotal hbound hco r q hr hq hrpos hqpos hevent hnot
end
