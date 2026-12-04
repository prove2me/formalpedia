-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.sphericalCharacter_paramChar_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:28.820855+00:00
-- url     : https://prove2.me/submissions/4ccbbbf0-8065-4235-b807-c398ab9e6f6a

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Theorems.hex_21.hex_92.Thm_GroundTheory_Automorphic_Spherical_evalAt_comp_satakeTransform_eq_iff
import Theorems.hex_35.hex_61.Thm_GroundTheory_Automorphic_Spherical_sphericalCharacter_paramChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra HeckeAlgebraLevel AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (z z' : Fin n → ℂˣ) :
    sphericalCharacter μ (isUnramified_paramChar (F := F) z) =
        sphericalCharacter μ (isUnramified_paramChar (F := F) z') ↔
      ∃ σ : Equiv.Perm (Fin n), z' = z ∘ σ := by
  rw [← evalAt_comp_satakeTransform_eq_iff (μ := μ) (F := F)]
  constructor
  · intro hzz
    exact AlgHom.ext fun h => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, ← sphericalCharacter_paramChar,
        ← sphericalCharacter_paramChar, hzz]
  · intro hzz
    exact AlgHom.ext fun h => by
      rw [sphericalCharacter_paramChar, sphericalCharacter_paramChar]
      exact AlgHom.congr_fun hzz h
end GroundTheory.Automorphic.Spherical
