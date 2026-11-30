-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisCore.modPow_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:44:58.26951+00:00
-- url     : https://prove2.me/submissions/3163137a-6a14-4b7d-bf87-2b730b5fe212

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_c6.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrincipalIdentityAssembly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCore
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.CompanionTheory.EisCore
theorem _root_.solution (x : IdeleGroup k) : Differentiable ℂ (modPow x) := by
  unfold modPow
  exact differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.2 (IdeleGroup.ideleModule k x).2.ne'))
end GlobalTheory.CompanionTheory.EisCore
