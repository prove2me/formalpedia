-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.proIso_of_unimodular_alternating
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:16:26.403302+00:00
-- url     : https://prove2.me/submissions/efb53c32-bec0-4668-8c33-ff47aab29905

import Mathlib
import Definitions.hex_f3.hex_c2.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ProIsoAt
import Definitions.hex_4c.hex_00.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProIsometryOfLocalIsometriesStatement
import Definitions.hex_b5.hex_64.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CmProjectiveModulePairingPStatement
import Definitions.hex_62.hex_92.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicIsometryEquivarianceStatement
import Definitions.hex_4d.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FreeIntOfProjectiveRingOfIntegers
import Theorems.hex_66.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_finite_int_of_finite_ringOfIntegers
import Theorems.hex_8b.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_free_int_of_projective_ringOfIntegers
import Theorems.hex_a4.hex_57.Thm_GlobalTheory_T_cm_projective_module_pairing_p
import Theorems.hex_45.hex_3e.Thm_GlobalTheory_T_padic_isometry_equivariance
import Theorems.hex_af.hex_0a.Thm_GlobalTheory_T_pro_isometry_of_local_isometries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (bar : 𝓞 E ≃+* 𝓞 E), (∀ a : 𝓞 E, ((bar a : 𝓞 E) : E) = IsCMField.complexConj E (a : E)) → Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E) → ∀ (L L' : Type) [AddCommGroup L] [Module (𝓞 E) L] [Module.Finite (𝓞 E) L] [Module.Projective (𝓞 E) L] [AddCommGroup L'] [Module (𝓞 E) L'] [Module.Finite (𝓞 E) L'] [Module.Projective (𝓞 E) L'] (B : LinearMap.BilinForm ℤ L) (B' : LinearMap.BilinForm ℤ L'), Module.finrank (𝓞 E) L = Module.finrank (𝓞 E) L' → (∀ x, B x x = 0) → Function.Bijective B → (∀ (a : 𝓞 E) x y, B (a • x) y = B x (bar a • y)) → (∀ x, B' x x = 0) → Function.Bijective B' → (∀ (a : 𝓞 E) x y, B' (a • x) y = B' x (bar a • y)) → Nonempty (ProIso (𝓞 E) B B') := by
  intro E _ _ _ bar hbar hun L L' _ _ _ _ _ _ _ _ B B' hrk hB hBb hBa hB' hBb' hBa'
  haveI : Module.Finite ℤ L := finite_int_of_finite_ringOfIntegers E L
  haveI : Module.Finite ℤ L' := finite_int_of_finite_ringOfIntegers E L'
  haveI : Module.Free ℤ L := free_int_of_projective_ringOfIntegers E L
  haveI : Module.Free ℤ L' := free_int_of_projective_ringOfIntegers E L'
  refine GlobalTheory.T.pro_isometry_of_local_isometries (𝓞 E) L L' B B' fun p hp => ?_
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ, h1, h2⟩ := GlobalTheory.T.cm_projective_module_pairing_p E bar hbar hun p L L' B B' hrk hB hBb hBa hB' hBb' hBa'
  exact GlobalTheory.T.padic_isometry_equivariance p (𝓞 E) L L' B B' φ h1 h2
end GlobalTheory.CompanionTheory.Ar
