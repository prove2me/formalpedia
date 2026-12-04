-- Prove2me | solution 1 for Formalism.L2.Ker.sumU_eq_inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:43:49.048884+00:00
-- url     : https://prove2.me/submissions/78cdff11-e374-4943-ae26-18447d959fbf

import Mathlib
import Definitions.hex_b0.hex_10.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkThind
import Definitions.hex_33.hex_e6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MemHalfBOEquiv
import Definitions.hex_81.hex_ee.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MLConjTranspose
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
import Definitions.hex_64.hex_66.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleEighthProof
import Definitions.hex_79.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkThindEq
import Theorems.hex_05.hex_1a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_AR_sqrt_pos
import Theorems.hex_ed.hex_2b.Thm_Formalism_L2_Th1_H_interReps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Ker
theorem _root_.solution {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ : AddSubgroup V} {F : V → ℂ} {S : Finset V} (hH : IsHerm H)
    (hS : IsSemiChar H Λ₂ α) (hF : F ∈ fixedBy H α Λ₁) (hSr : IsReps Λ₁ Λ₂ S) (hidx : relIdx Λ₁ Λ₂ ≠ 0) (z : V) :
    sumU H α S F z = ((Real.sqrt (relIdx Λ₁ Λ₂) : ℝ) : ℂ) * inter H α Λ₁ Λ₂ F z := by
  rw [Formalism.L2.Th1.H.interReps V H hH Λ₁ Λ₂ α hS F hF S hSr z]
  have h3 : ((Real.sqrt (relIdx Λ₁ Λ₂) : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hidx))).ne'
  field_simp
end Formalism.L2.Ker
