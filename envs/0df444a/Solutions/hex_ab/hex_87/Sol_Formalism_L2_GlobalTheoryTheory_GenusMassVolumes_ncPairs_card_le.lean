-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ncPairs_card_le
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:01:28.106482+00:00
-- url     : https://prove2.me/submissions/e369bc71-9c4f-4ef3-a38d-76983be08255

import Definitions.hex_cf.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremThreeAllUnitary
import Definitions.hex_aa.hex_68.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_VolumeAndDsigCompatOfCompatibleData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset
theorem _root_.solution {N : ℕ} (s : Fin N → Bool) :
    (∑ a : Fin N, (univ.filter (fun b : Fin N => a < b ∧ s a ≠ s b)).card) ≤ nPlus s * nMinus s  := by
  classical
  have h1 : (∑ a : Fin N, (Finset.univ.filter (fun b : Fin N => a < b ∧ s a ≠ s b)).card)
      = (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2 ∧ s p.1 ≠ s p.2)).card := by
    rw [Finset.card_filter]
    simp only [Finset.card_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [h1]
  unfold Formalism.MainNotions.StandardLattice.nPlus Formalism.MainNotions.StandardLattice.nMinus
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => if s p.1 = true then p else (p.2, p.1)) ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp
    obtain ⟨hlt, hne⟩ := hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_prod, Set.mem_setOf_eq]
    by_cases h : s p.1 = true
    · simp only [h, if_true, true_and]
      cases h2 : s p.2 <;> simp_all
    · simp only [h, if_false]
      have h' : s p.1 = false := by simpa using h
      have : s p.2 = true := by cases h2 : s p.2 <;> simp_all
      simp [this, h']
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hq
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp only at hp hq hpq
    by_cases h : s p1 = true <;> by_cases h' : s q1 = true <;> simp only [h, h', if_true, if_false] at hpq
    · exact hpq
    · exfalso
      obtain ⟨a, b⟩ := Prod.mk.inj hpq
      subst a; subst b
      have : s p2 = false := by cases h2 : s p2 <;> simp_all
      simp_all <;> exact absurd hp (not_lt.mpr hq.le)
    · exfalso
      obtain ⟨a, b⟩ := Prod.mk.inj hpq
      subst a; subst b
      simp_all <;> exact absurd hp (not_lt.mpr hq.le)
    · obtain ⟨a, b⟩ := Prod.mk.inj hpq
      subst a; subst b; rfl

