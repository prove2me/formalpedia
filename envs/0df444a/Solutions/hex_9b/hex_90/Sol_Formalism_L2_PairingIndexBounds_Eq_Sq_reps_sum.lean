-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Sq.reps_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:31:22.149159+00:00
-- url     : https://prove2.me/submissions/848781c1-d042-4ae8-9248-9eb00bfaa4cb

import Mathlib
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_35.hex_e4.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitTripleEquations_MuOneOfSplit
import Theorems.hex_bf.hex_f5.Thm_Formalism_L2_PairingIndexBounds_Eq_Sq_sep
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Sq
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.PairingIndexBounds.Eq.Sq
theorem _root_.solution {Λ Λ' A A' : AddSubgroup V} (hm : ∀ x, x ∈ A → x ∈ A' → x ∈ Λ)
    (hd : ∀ x ∈ Λ, ∃ a ∈ A, ∃ b ∈ A', a ∈ Λ ∧ b ∈ Λ ∧ x = a + b)
    (hd' : ∀ x ∈ Λ', ∃ a ∈ A, ∃ b ∈ A', a ∈ Λ' ∧ b ∈ Λ' ∧ x = a + b)
    {R R' : Finset V} (hR : IsReps Λ (Λ' ⊓ A) R) (hR' : IsReps Λ (Λ' ⊓ A') R') :
    IsReps Λ Λ' ((R ×ˢ R').image fun p => p.1 + p.2) ∧
      ∀ p ∈ R ×ˢ R', ∀ q ∈ R ×ˢ R', p.1 + p.2 = q.1 + q.2 → p = q := by
  have key : ∀ p ∈ R ×ˢ R', ∀ q ∈ R ×ˢ R', p.1 + p.2 - (q.1 + q.2) ∈ Λ → p = q := by
    intro p hp q hq h
    rw [Finset.mem_product] at hp hq
    have hp1 := AddSubgroup.mem_inf.1 (hR.1 _ hp.1)
    have hq1 := AddSubgroup.mem_inf.1 (hR.1 _ hq.1)
    have hp2 := AddSubgroup.mem_inf.1 (hR'.1 _ hp.2)
    have hq2 := AddSubgroup.mem_inf.1 (hR'.1 _ hq.2)
    have hs : (p.1 - q.1) + (p.2 - q.2) ∈ Λ := by
      have : (p.1 - q.1) + (p.2 - q.2) = p.1 + p.2 - (q.1 + q.2) := by abel
      rw [this]; exact h
    obtain ⟨h1, h2⟩ := sep hm hd (A.sub_mem hp1.2 hq1.2) (A'.sub_mem hp2.2 hq2.2) hs
    exact Prod.ext (hR.2.1 _ hp.1 _ hq.1 h1) (hR'.2.1 _ hp.2 _ hq.2 h2)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_product] at hp
    exact Λ'.add_mem (AddSubgroup.mem_inf.1 (hR.1 _ hp.1)).1 (AddSubgroup.mem_inf.1 (hR'.1 _ hp.2)).1
  · intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    rw [key p hp q hq hxy]
  · intro y hy
    obtain ⟨a, haA, b, hbA, haΛ, hbΛ, rfl⟩ := hd' y hy
    obtain ⟨r, hr, har⟩ := hR.2.2 a (AddSubgroup.mem_inf.2 ⟨haΛ, haA⟩)
    obtain ⟨r', hr', hbr⟩ := hR'.2.2 b (AddSubgroup.mem_inf.2 ⟨hbΛ, hbA⟩)
    refine ⟨r + r', Finset.mem_image.2 ⟨(r, r'), Finset.mem_product.2 ⟨hr, hr'⟩, rfl⟩, ?_⟩
    have : a + b - (r + r') = (a - r) + (b - r') := by abel
    rw [this]; exact Λ.add_mem har hbr
  · intro p hp q hq h
    apply key p hp q hq
    rw [h, sub_self]; exact Λ.zero_mem
end Formalism.L2.PairingIndexBounds.Eq.Sq
