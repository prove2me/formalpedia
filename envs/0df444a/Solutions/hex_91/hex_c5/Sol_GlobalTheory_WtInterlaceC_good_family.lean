-- Prove2me | solution 1 for GlobalTheory.WtInterlaceC.good_family
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:24:39.443039+00:00
-- url     : https://prove2.me/submissions/808c0d56-a40e-4499-b37a-949d8417e7b8

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_2e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnePowNotMemHeightOneAsIdeal
import Theorems.hex_24.hex_51.Thm_GlobalTheory_WtInterlaceC_Good_union
import Theorems.hex_f8.hex_46.Thm_GlobalTheory_WtInterlaceC_good_empty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.WtInterlaceC
open Finset GlobalTheory.SignedHC
theorem solution (A B : ℕ → Finset ℚ) (lo : ℕ) : ∀ n : ℕ,
    (∀ i, lo ≤ i → i < lo + n → Good (-1) 0 0 (A i) (B i)) →
    (∀ i j, lo ≤ i → i < j → j < lo + n → ∀ x ∈ A i ∪ B i, ∀ y ∈ A j ∪ B j, y < x) →
    Good (-1) 0 0 ((Ico lo (lo + n)).biUnion A) ((Ico lo (lo + n)).biUnion B) := by
  intro n
  induction n with
  | zero => intro _ _; simpa using good_empty
  | succ n ih =>
    intro hg hsep
    have e : Ico lo (lo + (n + 1)) = insert (lo + n) (Ico lo (lo + n)) := by
      ext i; simp only [mem_insert, mem_Ico]; omega
    rw [e, biUnion_insert, biUnion_insert, union_comm (A (lo + n)), union_comm (B (lo + n))]
    have h1 := ih (fun i h1 h2 => hg i h1 (by omega)) (fun i j h1 h2 h3 => hsep i j h1 h2 (by omega))
    have h2 := hg (lo + n) (by omega) (by omega)
    have := h1.union h2 ?_ (le_refl _) (le_refl _) (by norm_num) (by norm_num)
    · simpa using this
    · intro x hx y hy
      have hx' : x ∈ (Ico lo (lo + n)).biUnion (fun i => A i ∪ B i) := by
        rw [biUnion_union]; exact hx
      obtain ⟨i, hi, hx''⟩ := mem_biUnion.1 hx'
      rw [mem_Ico] at hi
      exact hsep i (lo + n) hi.1 hi.2 (by omega) x hx'' y hy
