-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.DomLE.antisymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:28:52.420188+00:00
-- url     : https://prove2.me/submissions/63348178-cf66-4aa1-96ad-381de4ccb0af

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Theorems.hex_22.hex_51.Thm_GroundTheory_Automorphic_Spherical_DomLE_ell_le
import Theorems.hex_f4.hex_75.Thm_GroundTheory_Automorphic_Spherical_DomLE_eq_of_ell_eq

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
theorem _root_.solution {l ν : Fin n → ℤ} (h₁ : DomLE l ν) (h₂ : DomLE ν l) : l = ν :=
  h₁.eq_of_ell_eq (le_antisymm h₂.ell_le h₁.ell_le)
end DomLE
end GroundTheory.Automorphic.Spherical
