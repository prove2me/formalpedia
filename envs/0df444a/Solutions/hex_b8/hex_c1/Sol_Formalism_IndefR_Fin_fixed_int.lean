-- Prove2me | solution 1 for Formalism.IndefR.Fin.fixed_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:05:25.212936+00:00
-- url     : https://prove2.me/submissions/2a05fb17-2f53-4b4f-97fe-f78bba3044bd

import Definitions.hex_f2.hex_e0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemLoc
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin
theorem _root_.solution (y : 𝓞 D.host.E) (hy : star (y : D.host.E) = y) :
    ∃ f : 𝓞 D.host.F, algebraMap D.host.F D.host.E (f : D.host.F) = (y : D.host.E) := by
  haveI : NumberField.IsCMField D.host.E := D.host.isCMField_hostE
  have hmem : (y : D.host.E) ∈ NumberField.maximalRealSubfield D.host.E := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro φ
    have h := NumberField.IsCMField.complexEmbedding_complexConj D.host.E φ (y : D.host.E)
    have hs : (NumberField.IsCMField.complexConj D.host.E) (y : D.host.E) = y := hy
    rw [hs] at h
    exact h.symm
  have hint : IsIntegral ℤ (⟨(y : D.host.E), hmem⟩ : D.host.F) := by
    have h := NumberField.RingOfIntegers.isIntegral_coe y
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ D.host.F D.host.E)
      (IsScalarTower.toAlgHom ℤ D.host.F D.host.E : D.host.F →+* D.host.E).injective).mp h
  exact ⟨⟨⟨(y : D.host.E), hmem⟩, hint⟩, rfl⟩
end Formalism.IndefR.Fin
