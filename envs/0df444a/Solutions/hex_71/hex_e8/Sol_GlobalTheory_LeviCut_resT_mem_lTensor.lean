-- Prove2me | solution 1 for GlobalTheory.LeviCut.resT_mem_lTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:51.730653+00:00
-- url     : https://prove2.me/submissions/c4265a60-7928-4251-9fe7-fa585bc4ed6a

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionLatticeTensorOfSubstitutionSt
import Theorems.hex_4b.hex_bd.Thm_P2M_GlobalTheory_LeviCut_bidet_map__529da4d86043
import Theorems.hex_73.hex_39.Thm_GlobalTheory_LeviCut_phiR_psiR
import Theorems.hex_89.hex_a1.Thm_GlobalTheory_LeviCut_phiR_map
import Theorems.hex_85.hex_77.Thm_GlobalTheory_LeviCut_mul_mem_range_lTensor
import Theorems.hex_f5.hex_c3.Thm_Formalism_GradedWeylDivisibility_bidetMem
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_68.hex_af.Thm_Formalism_GradedWeylDivisibility_standardMonomialSpanDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
namespace GlobalTheory.LeviCut
theorem _root_.solution (hS : SubstMem) (p q : ℕ) (ν : Fin (p + q) → ℕ)
    (f : MvPolynomial (Fin (p + q) × Fin (p + q)) ℤ) (hf : f ∈ dualWeyl ℤ (p + q) (p + q) ν) :
    resT ℤ p q f ∈ LinearMap.range (LinearMap.lTensor (MvPolynomial (Fin p × Fin p) ℤ)
      (dualWeyl ℤ q q (fun j => ν (Fin.natAdd p j))).subtype) := by
  have hg : aeval (psiR p q) (map (C : ℤ →+* MvPolynomial (Fin p × Fin p) ℤ) f) ∈
      dualWeyl (MvPolynomial (Fin p × Fin p) ℤ) q q (fun j => ν (Fin.natAdd p j)) := by
    refine hS (MvPolynomial (Fin p × Fin p) ℤ) q (p + q) (Fin.natAdd p) (Fin.strictMono_natAdd p) (psiR p q)
      ?_ ?_ ?_ ν _ (dualWeylMap ℤ _ C _ _ ν f hf)
    · intro a s; simp [psiR]
    · intro x s hx
      induction x using Fin.addCases with
      | left a => simp [psiR]
      | right b => exact absurd ⟨b, rfl⟩ hx
    · intro x y hy
      induction y using Fin.addCases with
      | right t => exact absurd ⟨t, rfl⟩ hy
      | left s =>
        induction x using Fin.addCases with
        | left a => exact ⟨X (a, s), by simp [psiR]⟩
        | right b => exact ⟨0, by simp [psiR]⟩
  rw [standardMonomialSpanDomain] at hg
  rw [← phiR_psiR]
  refine Submodule.span_induction (p := fun g _ => phiR p q g ∈ LinearMap.range
    (LinearMap.lTensor (MvPolynomial (Fin p × Fin p) ℤ) (dualWeyl ℤ q q (fun j => ν (Fin.natAdd p j))).subtype))
    ?_ ?_ ?_ ?_ hg
  · rintro g ⟨K, sz, hsz, I, hsh, rfl⟩
    rw [← bidet_map' (C : ℤ →+* MvPolynomial (Fin p × Fin p) ℤ), phiR_map]
    exact ⟨1 ⊗ₜ ⟨bideterminant ℤ sz hsz I, hsh ▸ bidetMem ℤ q q K sz hsz I⟩, rfl⟩
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro u x _ hx
    rw [smul_eq_C_mul, map_mul]
    have : phiR p q (C u) = u ⊗ₜ 1 := by simp [phiR]
    rw [this]; exact mul_mem_range_lTensor _ u _ hx
end GlobalTheory.LeviCut
