-- Prove2me | solution 1 for GlobalTheory.LFun.UnrAt.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:28:39.680135+00:00
-- url     : https://prove2.me/submissions/9b00491e-7c9c-4174-8653-57a56820c3a6

import Mathlib
import Definitions.hex_8c.hex_de.Def_Formalism_SatakeDualWeyl_StatementG
import Definitions.hex_f2.hex_4f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedLocW
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Formalism.L2.Host (HChar IsUnitAt IsUnifAt atFin unif)
variable (χ ψ : (AF F ⊗[F] E)ˣ →* Circle) (w : HeightOneSpectrum (𝓞 E))
variable {χ ψ w}
namespace GlobalTheory.LFun
namespace UnrAt
theorem _root_.solution (h : UnrAt χ w) (h' : UnrAt ψ w) : UnrAt (χ * ψ) w := fun x hx =>
  (map_mul Circle.toUnits _ _).trans (show locChar χ w x * locChar ψ w x = 1 by rw [h x hx, h' x hx, one_mul])
end UnrAt
end GlobalTheory.LFun
