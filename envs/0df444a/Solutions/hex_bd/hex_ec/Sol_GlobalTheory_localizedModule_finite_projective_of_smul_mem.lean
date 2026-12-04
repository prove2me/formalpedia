-- Prove2me | solution 1 for GlobalTheory.localizedModule_finite_projective_of_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:32:26.8416+00:00
-- url     : https://prove2.me/submissions/34a93134-5cb7-4690-bf3f-9df6ddb0acf7

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_44.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizedLatticeFiniteProjective
import Theorems.hex_38.hex_72.Thm_GlobalTheory_isLocalizedModule_of_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct GlobalTheory.PerfdLat
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution
    (A : Type) [CommRing A] (f : A) (h : ℕ) (L : Submodule A (Fin h → A))
    (hL : ∀ x : Fin h → A, f • x ∈ L) :
    Module.Finite (Localization.Away f) (LocalizedModule (Submonoid.powers f) L) ∧
      Module.Projective (Localization.Away f) (LocalizedModule (Submonoid.powers f) L) := by
  let g : (Fin h → A) →ₗ[A] (Fin h → Localization.Away f) :=
    LinearMap.pi fun i => Algebra.linearMap A (Localization.Away f) ∘ₗ LinearMap.proj i
  haveI : IsLocalizedModule (Submonoid.powers f) g :=
    IsLocalizedModule.pi (Submonoid.powers f) (fun _ : Fin h => Algebra.linearMap A (Localization.Away f))
  haveI := isLocalizedModule_of_smul_mem f L hL g
  let e := (IsLocalizedModule.iso (Submonoid.powers f) (g ∘ₗ L.subtype)).extendScalarsOfIsLocalization
    (Submonoid.powers f) (Localization.Away f)
  exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩
end GlobalTheory
