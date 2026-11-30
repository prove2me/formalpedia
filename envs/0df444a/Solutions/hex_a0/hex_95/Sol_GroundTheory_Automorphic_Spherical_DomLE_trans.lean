-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.DomLE.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:26:49.148157+00:00
-- url     : https://prove2.me/submissions/e0c638b2-511a-4197-9ded-a4e3e0ac7278

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular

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
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
namespace DomLE
theorem _root_.solution {l ν ν' : Fin n → ℤ} (h₁ : DomLE l ν) (h₂ : DomLE ν ν') : DomLE l ν' :=
  ⟨fun m hm => (h₂.1 m hm).trans (h₁.1 m hm), h₁.2.trans h₂.2⟩
end DomLE
end GroundTheory.Automorphic.Spherical
