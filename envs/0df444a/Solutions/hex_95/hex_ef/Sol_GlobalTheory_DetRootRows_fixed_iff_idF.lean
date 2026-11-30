-- Prove2me | solution 1 for GlobalTheory.DetRootRows.fixed_iff_idF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:59:47.587811+00:00
-- url     : https://prove2.me/submissions/aaef884b-cf07-4517-816d-ba20ebf44e2d

import Mathlib
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_39.hex_f9.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ExistsBaseRingOfConjugationFixedTensor
import Theorems.hex_08.hex_7c.Thm_GlobalTheory_DetRootRows_sigR_algebraMap
import Theorems.hex_47.hex_23.Thm_GlobalTheory_DetRootRows_fixed_mem_range
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct
open GlobalTheory GlobalTheory.DetRootRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.DetRootRows
theorem _root_.solution (y : (AE D)ˣ) : cA D (y : AE D) = y ↔ ∃ a, idF D a = y := by
  constructor
  · intro hy
    have hy' : cA D ((y⁻¹ : (AE D)ˣ) : AE D) = (y⁻¹ : (AE D)ˣ) := by
      have h1 : cA D (y : AE D) * cA D ((y⁻¹ : (AE D)ˣ) : AE D) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hy] at h1
      exact (Units.inv_eq_of_mul_eq_one_right h1).symm
    obtain ⟨a, ha⟩ := fixed_mem_range _ hy
    obtain ⟨b, hb⟩ := fixed_mem_range _ hy'
    have hinj : Function.Injective (algebraMap (AF D.host.F) (AE D)) :=
      Algebra.TensorProduct.includeLeft_injective (S := D.host.F) (algebraMap D.host.F D.host.E).injective
    have hab : a * b = 1 := hinj (by rw [map_mul, ha, hb, map_one, Units.mul_inv])
    exact ⟨Units.mkOfMulEqOne a b hab, Units.ext ha⟩
  · rintro ⟨a, rfl⟩
    exact sigR_algebraMap D.sp.cm.sig (a : AF D.host.F)
end GlobalTheory.DetRootRows
