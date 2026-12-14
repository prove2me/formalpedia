-- Prove2me | solution 1 for KleeWalkup67.FiveStep.ncard_vertices_eq
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T20:31:43.774299+00:00
-- url     : https://prove2.me/submissions/09c6e26b-6dd2-4926-aef1-15f6d6b4d374

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
import Theorems.hex_b4.hex_b9.Thm_KleeWalkup67_FiveStep_tightSet_injOn_vertices
import Theorems.hex_4d.hex_bc.Thm_KleeWalkup67_FiveStep_ncard_extremePoints_faceOf_row
import Theorems.hex_e5.hex_76.Thm_KleeWalkup67_FiveStep_extremePoints_faceOf_subset

open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

/-- **A simple bounded 2-dimensional facet presentation with `n` rows has exactly `n`
vertices.** -/
theorem ncard_vertices_eq_aux {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e) (hs : IsSimple c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) :
    (Set.extremePoints ℝ (Hirsch.Hpoly c e)).ncard = n := by
  classical
  set V : Set (EuclideanSpace ℝ (Fin 2)) := Set.extremePoints ℝ (Hirsch.Hpoly c e) with hV
  -- finiteness: vertices inject into pairs of rows
  have hpair : ∀ p : {v // v ∈ V}, ∃ a b : Fin n, a ≠ b ∧ TightSet c e p.1 = {a, b} := fun p =>
    Set.ncard_eq_two.mp (hs.2 p.1 p.2)
  choose a b hab hT using hpair
  have hinj2 : Function.Injective (fun p : {v // v ∈ V} => (a p, b p)) := by
    intro p q hpq
    have ha : a p = a q := congrArg Prod.fst hpq
    have hb : b p = b q := congrArg Prod.snd hpq
    have h1 : TightSet c e p.1 = TightSet c e q.1 := by
      rw [hT p, hT q, ha, hb]
    exact Subtype.ext (tightSet_injOn_vertices c e p.2 q.2 h1)
  haveI : Fintype {v // v ∈ V} :=
    Fintype.ofInjective (fun p : {v // v ∈ V} => (a p, b p)) hinj2
  have hfinV : V.Finite := Set.finite_coe_iff.mp inferInstance
  set VF : Finset (EuclideanSpace ℝ (Fin 2)) := hfinV.toFinset with hVFdef
  have hVF_coe : (VF : Set (EuclideanSpace ℝ (Fin 2))) = V := hfinV.coe_toFinset
  have hcardV : VF.card = V.ncard := by
    rw [← Set.ncard_coe_finset, hVF_coe]
  -- each vertex has exactly 2 tight rows
  have hdeg_v : ∀ v ∈ VF,
      (Finset.univ.filter (fun i : Fin n => i ∈ TightSet c e v)).card = 2 := by
    intro v hv
    have hvV : v ∈ V := by rw [← hVF_coe]; exact hv
    have h2 : (TightSet c e v).ncard = 2 := hs.2 v hvV
    have hset : ((Finset.univ.filter (fun i : Fin n => i ∈ TightSet c e v)) : Set (Fin n))
        = TightSet c e v := by
      ext i
      simp
    rw [← Set.ncard_coe_finset, hset]
    exact h2
  -- each row has exactly 2 vertices
  have hdeg_i : ∀ i : Fin n, (VF.filter (fun v => i ∈ TightSet c e v)).card = 2 := by
    intro i
    have hset : ((VF.filter (fun v => i ∈ TightSet c e v)) : Set (EuclideanSpace ℝ (Fin 2)))
        = Set.extremePoints ℝ (faceOf c e {i}) := by
      ext v
      simp only [Finset.mem_coe, Finset.mem_filter]
      constructor
      · rintro ⟨hvVF, hti⟩
        have hvV : v ∈ V := by rw [← hVF_coe]; exact hvVF
        have hmem : v ∈ faceOf c e {i} := by
          refine ⟨extremePoints_subset hvV, ?_⟩
          intro j hj
          rw [Finset.mem_singleton] at hj
          subst hj
          exact hti
        exact (inter_extremePoints_subset_extremePoints_of_subset (fun y hy => hy.1))
          ⟨hmem, hvV⟩
      · intro hv
        refine ⟨?_, ?_⟩
        · refine Finset.mem_coe.mp ?_
          rw [hVF_coe]
          exact extremePoints_faceOf_subset c e {i} hv
        · exact hv.1.2 i (Finset.mem_singleton_self i)
    rw [← Set.ncard_coe_finset, hset]
    exact (ncard_extremePoints_faceOf_row c e hf hb i).1
  -- double counting the incidence set
  set Inc : Finset (EuclideanSpace ℝ (Fin 2) × Fin n) :=
    (VF ×ˢ Finset.univ).filter (fun p => p.2 ∈ TightSet c e p.1) with hIncdef
  have hcount_v : Inc.card
      = ∑ v ∈ VF, (Finset.univ.filter (fun i : Fin n => i ∈ TightSet c e v)).card := by
    simp only [hIncdef, Finset.card_filter]
    rw [Finset.sum_product]
  have hcount_i : Inc.card
      = ∑ i : Fin n, (VF.filter (fun v => i ∈ TightSet c e v)).card := by
    simp only [hIncdef, Finset.card_filter]
    rw [Finset.sum_product, Finset.sum_comm]
  have h1 : Inc.card = 2 * VF.card := by
    rw [hcount_v]
    calc ∑ v ∈ VF, (Finset.univ.filter (fun i : Fin n => i ∈ TightSet c e v)).card
        = ∑ v ∈ VF, 2 := Finset.sum_congr rfl hdeg_v
      _ = VF.card * 2 := by simp
      _ = 2 * VF.card := by ring
  have h2 : Inc.card = 2 * n := by
    rw [hcount_i]
    calc ∑ i : Fin n, (VF.filter (fun v => i ∈ TightSet c e v)).card
        = ∑ i : Fin n, 2 := Finset.sum_congr rfl (fun i _ => hdeg_i i)
      _ = n * 2 := by simp
      _ = 2 * n := by ring
  have hVn : VF.card = n := by omega
  rw [← hcardV]
  exact hVn

end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **A simple bounded 2-dimensional facet presentation with `n` rows has exactly `n`
vertices.** -/
theorem solution {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : KleeWalkup67.FiveStep.IsFacetPresentation c e) (hs : KleeWalkup67.FiveStep.IsSimple c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) :
    (Set.extremePoints ℝ (Hirsch.Hpoly c e)).ncard = n :=
  ncard_vertices_eq_aux c e hf hs hb