-- Prove2me | solution 1 for GlobalTheory.StepLaw.TypeDatum.IsTop.move
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:37:35.691121+00:00
-- url     : https://prove2.me/submissions/1118ed1e-5461-453c-8af1-f10af590fcfc

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
import Theorems.hex_a1.hex_13.Thm_GlobalTheory_StepLaw_TypeDatum_lowZero_mul
import Theorems.hex_d7.hex_a7.Thm_GlobalTheory_StepLaw_TypeDatum_mem_twoBlockTriangular_of_blockTriangular
import Theorems.hex_69.hex_a5.Thm_GlobalTheory_StepLaw_TypeDatum_restrictTopBlock_restrictTopBlock
import Theorems.hex_e6.hex_5f.Thm_GlobalTheory_StepLaw_TypeDatum_topL_mul
import Theorems.hex_fe.hex_20.Thm_GlobalTheory_StepLaw_TypeDatum_top_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StepLaw GlobalTheory.StepLaw.TypeDatum
variable {κ : Type} [CommRing κ] {a b r t j : ℕ}
theorem solution (hab : a ≤ b) (ha : r ≤ a) (hb : r ≤ b) (ea : a = r + j * t) (eb : b = r + (j + 1) * t)
    {y : Matrix (Fin b) (Fin a) κ} {g gS : GL (Fin a) κ} {gT : GL (Fin b) κ} (h : IsTop t ha y g)
    (hS : gS ∈ blockTri (blkOf r t)) (hT : gT ∈ blockTri (blkOf r t)) (hST : upperLeftBlock ha gS = upperLeftBlock hb gT) :
    IsTop t ha ((gT⁻¹).val * y * gS.val) ((upperLeftBlock hab gT)⁻¹ * g * gS) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have t2 := mem_twoBlockTriangular_of_blockTriangular ea eb hT
  have tm := top_mem hab t2 hT
  have hinv : upperLeftBlock hab gT⁻¹ = (upperLeftBlock hab gT)⁻¹ := extendOne_inv _ t2
  refine ⟨lowZero_mul (Subgroup.inv_mem _ t2) h1 _, ?_, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ tm) h3) hS, ?_⟩
  · rw [topL_mul hab (Subgroup.inv_mem _ t2) h1, hinv, ← h2, Units.val_mul, Units.val_mul]
  · have le := blockTri_blkOf_le (κ := κ) (n := a) r t
    have m1 : upperLeftBlock ha ((upperLeftBlock hab gT)⁻¹ * g * gS) = upperLeftBlock ha ((upperLeftBlock hab gT)⁻¹ * g) * upperLeftBlock ha gS :=
      extendMatrixByIdentityAlongIndices_mul _ (le (Subgroup.mul_mem _ (Subgroup.inv_mem _ tm) h3)) (le hS)
    have m2 : upperLeftBlock ha ((upperLeftBlock hab gT)⁻¹ * g) = upperLeftBlock ha (upperLeftBlock hab gT)⁻¹ * upperLeftBlock ha g :=
      extendMatrixByIdentityAlongIndices_mul _ (le (Subgroup.inv_mem _ tm)) (le h3)
    have m3 : upperLeftBlock ha (upperLeftBlock hab gT)⁻¹ = (upperLeftBlock ha (upperLeftBlock hab gT))⁻¹ := extendOne_inv _ (le tm)
    rw [m1, m2, m3, h4, restrictTopBlock_restrictTopBlock hab ha hb t2 hT, hST, mul_one, inv_mul_cancel]
