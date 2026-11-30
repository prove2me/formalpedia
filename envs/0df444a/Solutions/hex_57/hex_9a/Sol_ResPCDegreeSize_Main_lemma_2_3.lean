-- Prove2me | solution 1 for ResPCDegreeSize.Main.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:04:42.536126+00:00
-- url     : https://prove2.me/submissions/64783797-5ac0-4f83-aec8-4dc4f578d599

import Mathlib
import Definitions.hex_db.hex_60.Def_ResPCDegreeSize_Main_PolynomialCalculus
import Definitions.hex_15.hex_34.Def_ResPCDegreeSize_Main_RankMaps
import Theorems.hex_c3.hex_c8.Thm_ResPCDegreeSize_Main_fact_2_1
open MvPolynomial
open ResPCDegreeSize.Main

namespace ResPCDegreeSize.AuxL23

theorem totalDegree_map_le' {n p : ℕ} {E : Type*} [Field E] [Algebra (ZMod p) E]
    (w : Poly n p) : (MvPolynomial.map (algebraMap (ZMod p) E) w).totalDegree ≤ w.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)

theorem map_smul' {n p : ℕ} {E : Type*} [Field E] [Algebra (ZMod p) E]
    (r : ZMod p) (w : Poly n p) :
    MvPolynomial.map (algebraMap (ZMod p) E) (r • w) =
      (algebraMap (ZMod p) E r) • MvPolynomial.map (algebraMap (ZMod p) E) w := by
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]

theorem key {n p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Algebra (ZMod p) E]
    (W : Submodule (ZMod p) (Poly n p)) (k : ℕ) (f : MvPolynomial (Fin n) E)
    (hf : f ∈ extendScalars E W) (hk : f.totalDegree ≤ k) :
    f ∈ extendScalars E (W ⊓ V n p k) := by
  classical
  obtain ⟨N, e, g, hfe⟩ := Submodule.mem_span_set'.mp hf
  have hg : ∀ i, ∃ w ∈ (W : Set (Poly n p)),
      MvPolynomial.map (algebraMap (ZMod p) E) w = (g i : MvPolynomial (Fin n) E) :=
    fun i => (g i).2
  choose w hwW hw using hg
  let B := Module.Basis.ofVectorSpace (ZMod p) E
  let T : Finset _ := Finset.univ.biUnion (fun i => (B.repr (e i)).support)
  let c : _ → Poly n p := fun α => ∑ i, (B.repr (e i) α) • w i
  have hcW : ∀ α, c α ∈ W := fun α =>
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hwW i))
  have hei : ∀ i, e i = ∑ α ∈ T, B.repr (e i) α • B α := by
    intro i
    have hsub : (B.repr (e i)).support ⊆ T := fun α hα =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hα⟩
    have h1 := B.linearCombination_repr (e i)
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hsub _ (by simp)] at h1
    exact h1.symm
  have hf' : f = ∑ α ∈ T, B α • MvPolynomial.map (algebraMap (ZMod p) E) (c α) := by
    rw [← hfe]
    have : ∀ i, e i • (g i : MvPolynomial (Fin n) E) =
        ∑ α ∈ T, B α • MvPolynomial.map (algebraMap (ZMod p) E) (B.repr (e i) α • w i) := by
      intro i
      rw [← hw i]
      conv_lhs => rw [hei i]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [map_smul', smul_smul, Algebra.smul_def (B.repr (e i) α) (B α), mul_comm (B α)]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    simp only [c, map_sum, Finset.smul_sum]
  have hcoeff : ∀ α ∈ T, ∀ m : Fin n →₀ ℕ, k < (m.sum fun _ e => e) → coeff m (c α) = 0 := by
    intro α hα m hm
    have hfm : coeff m f = 0 := by
      by_contra h
      have := le_totalDegree (mem_support_iff.mpr h)
      omega
    rw [hf', coeff_sum] at hfm
    have h2 : ∑ β ∈ T, coeff m (c β) • B β = 0 := by
      rw [← hfm]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [coeff_smul, coeff_map, smul_eq_mul, Algebra.smul_def, mul_comm]
    exact linearIndependent_iff'.mp B.linearIndependent T _ h2 α hα
  have hcV : ∀ α ∈ T, c α ∈ V n p k := by
    intro α hα
    rw [mem_restrictTotalDegree]
    unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun m hm => ?_
    by_contra h
    push Not at h
    exact (mem_support_iff.mp hm) (hcoeff α hα m h)
  rw [hf']
  refine Submodule.sum_mem _ (fun α hα => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  exact ⟨c α, ⟨hcW α, hcV α hα⟩, rfl⟩

end ResPCDegreeSize.AuxL23

open ResPCDegreeSize.AuxL23 in
theorem solution {n p : ℕ} [Fact p.Prime] (Q : Set (Poly n p)) (_hQ : boolAxioms n p ⊆ Q)
    (D : ℕ) (E : Type*) [Field E] [Algebra (ZMod p) E] :
    (∀ k : ℕ, k ≤ D →
      extendScalars E (CD Q D ⊓ V n p k) =
        extendScalars E (CD Q D) ⊓ MvPolynomial.restrictTotalDegree (Fin n) E k) ∧
    (∀ f g : MvPolynomial (Fin n) E, f ∈ extendScalars E (CD Q D) →
      f.totalDegree + g.totalDegree ≤ D → f * g ∈ extendScalars E (CD Q D)) := by
  classical
  refine ⟨fun k _ => le_antisymm ?_ ?_, ?_⟩
  · refine le_inf (Submodule.span_mono (Set.image_mono inf_le_left)) ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw2 : w ∈ V n p k := hw.2
    rw [mem_restrictTotalDegree] at hw2
    rw [SetLike.mem_coe, mem_restrictTotalDegree]
    exact le_trans (totalDegree_map_le' w) hw2
  · rintro f ⟨hf, hk⟩
    exact key _ k f hf ((mem_restrictTotalDegree _ _ _).mp hk)
  · intro f g hf hfg
    have hf2 := key (CD Q D) f.totalDegree f hf le_rfl
    refine Submodule.span_induction (p := fun u _ => u * g ∈ extendScalars E (CD Q D))
      ?_ ?_ ?_ ?_ hf2
    · rintro _ ⟨w, ⟨hwC, hwV⟩, rfl⟩
      have hwdeg : w.totalDegree ≤ f.totalDegree := (mem_restrictTotalDegree _ _ _).mp hwV
      rw [g.as_sum, Finset.mul_sum]
      refine Submodule.sum_mem _ (fun β hβ => ?_)
      have hmon : monomial β (coeff β g) = coeff β g • (monomial β (1 : E)) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hmon, mul_smul_comm]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨w * monomial β 1, ?_, ?_⟩)
      · refine (fact_2_1 Q D).2 w _ hwC ?_
        have h1 := totalDegree_monomial_le β (1 : ZMod p)
        have h2 := le_totalDegree hβ
        simp only [Function.id_def] at h1
        omega
      · rw [map_mul, map_monomial, map_one]
    · simp
    · intro x y _ _ hx hy
      rw [add_mul]; exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
