-- Prove2me | solution 1 for CoupledLayerCodes.quotient_independent_reps
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:34:39.857506+00:00
-- url     : https://prove2.me/submissions/e28281d4-a43e-4139-9c2f-08ffbb190693

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient

open CoupledLayerCodes

namespace P2M_b78fc14c

open CoupledLayerCodes

lemma free_right_cancel {G X : Type*} [Group G] (act : X → G → X) (hact : IsRightAction act)
    (hfree : IsFreeRight act) (x : X) (g h : G) (e : act x g = act x h) : g = h := by
  have h1 : act (act x g) h⁻¹ = act (act x h) h⁻¹ := by rw [e]
  rw [hact.2, hact.2, mul_inv_cancel, hact.1] at h1
  have := hfree x _ h1
  exact mul_inv_eq_one.mp this

lemma cliff_symm_mul {G : Type*} [Group G] (c : G → Cliff1) (hc : IsCliffRep c) (g h : G)
    (x : Pauli1) : (c (g * h)).symm x = (c g).symm ((c h).symm x) := by
  rw [hc g h, LinearEquiv.symm_trans_apply]

end P2M_b78fc14c

theorem solution {G Q : Type*} [Group G] (act : Q → G → Q) (c : G → Cliff1)
    (rep : Q → Q) (elt : Q → G) (hact : IsRightAction act) (hfree : IsFreeRight act)
    (hc : IsCliffRep c) (hsec : IsRightSection act rep elt) :
    (∀ (rep' : Q → Q) (elt' : Q → G), IsRightSection act rep' elt' →
      ∀ (P : Pauli Q) (r r' : Q) (g : G), r = act r' g → rep r = r → rep' r' = r' →
        quotT c rep' elt' P r' = (c g).symm (quotT c rep elt P r)) ∧
    (∀ (P P' : Pauli Q) (g : G), P = actR act c g P' →
      ∀ r, quotT c rep elt P' r = quotT c rep elt P r) := by
  constructor
  · intro rep' elt' hsec' P r r' g hr hrep hrep'
    unfold quotT
    rw [map_sum]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro q _
    -- the two filter conditions agree
    have hiff : rep' q = r' ↔ rep q = r := by
      constructor
      · intro h
        have hq : act r' (elt' q) = q := by rw [← h]; exact hsec'.1 q
        rw [← hq, hsec.2, ← hrep, hr, hsec.2]
      · intro h
        have hq : act r (elt q) = q := by rw [← h]; exact hsec.1 q
        rw [← hq, hsec'.2, hr, hsec'.2, hrep']
    by_cases h' : rep' q = r'
    · have h : rep q = r := hiff.mp h'
      rw [if_pos h', if_pos h]
      -- `elt' q = g * elt q` by freeness
      have helt : elt' q = g * elt q := by
        apply P2M_b78fc14c.free_right_cancel act hact hfree r'
        rw [← hact.2, ← hr]
        conv_rhs => rw [← h]
        rw [hsec.1, ← h', hsec'.1]
      rw [helt, P2M_b78fc14c.cliff_symm_mul c hc]
    · have h : ¬ rep q = r := fun h => h' (hiff.mpr h)
      rw [if_neg h', if_neg h]
  · classical
    intro P P' g hP r
    subst hP
    have hinj : Function.Injective (fun x => act x g) := by
      intro a b hab
      have h1 : act (act a g) g⁻¹ = act (act b g) g⁻¹ := by
        simp only at hab
        rw [hab]
      rwa [hact.2, hact.2, mul_inv_cancel, hact.1, hact.1] at h1
    have hsupp : (actR act c g P').support = P'.support.image (fun x => act x g) := by
      unfold actR permute
      rw [Finsupp.mapDomain_support_of_injective hinj,
        Finsupp.support_mapRange_of_injective _ _ (c g).injective]
    have hval : ∀ x, (actR act c g P') (act x g) = c g (P' x) := by
      intro x
      unfold actR permute
      rw [Finsupp.mapDomain_apply hinj, Finsupp.mapRange_apply]
    -- `elt (x · g) = elt x * g` by freeness
    have helt : ∀ x, elt (act x g) = elt x * g := by
      intro x
      apply P2M_b78fc14c.free_right_cancel act hact hfree (rep x)
      have e1 : act (rep x) (elt (act x g)) = act x g := by
        conv_lhs => rw [← hsec.2 x g]
        exact hsec.1 _
      rw [e1, ← hact.2, hsec.1]
    unfold quotT
    rw [hsupp, Finset.filter_image, Finset.sum_image hinj.injOn]
    refine Finset.sum_congr ?_ ?_
    · apply Finset.filter_congr
      intro x _
      rw [hsec.2]
    · intro x _
      rw [hval, helt, P2M_b78fc14c.cliff_symm_mul c hc, LinearEquiv.symm_apply_apply]
