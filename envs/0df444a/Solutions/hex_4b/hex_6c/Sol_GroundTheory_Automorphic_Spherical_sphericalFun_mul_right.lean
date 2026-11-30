-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.sphericalFun_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:34:37.496511+00:00
-- url     : https://prove2.me/submissions/32116aac-6bdc-4f6b-b343-e455e42dfe86

import Mathlib
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra Parabolic AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue'
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {χ : levi F n (id : Fin n → Fin n) →* ℂ} (hχ : IsUnramified χ)
    (g : GL (Fin n) F) {k : GL (Fin n) F} (hk : k ∈ integralGL F n) :
    sphericalFun χ (g * k) = sphericalFun χ g := by
  obtain ⟨b, k', hk', rfl⟩ := exists_borel_mul g
  rw [mul_assoc, sphericalFun_mul hχ _ (mul_mem hk' hk), sphericalFun_mul hχ _ hk']
end GroundTheory.Automorphic.Spherical
