-- Prove2me | solution 1 for LevelTowerAlt.index_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:46:27.137239+00:00
-- url     : https://prove2.me/submissions/8237ebe0-42a4-4b21-9954-72f5a9f65372

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] {M N : Type} [AddCommGroup M] [Module (𝓞 E) M] [AddCommGroup N]
  [Module (𝓞 E) N]
namespace LevelTowerAlt
theorem _root_.solution [Module.Free (𝓞 E) M] [Module.Finite (𝓞 E) M] (f : M →ₗ[𝓞 E] M) (hf : Function.Injective f) :
    (LinearMap.range f).toAddSubgroup.index = (Algebra.norm ℤ (LinearMap.det f)).natAbs := by
  classical
  haveI : Module.Free ℤ M := Module.Free.trans (S := 𝓞 E)
  haveI : Module.Finite ℤ M := Module.Finite.trans (𝓞 E) M
  set g : M →ₗ[ℤ] M := f.restrictScalars ℤ with hg
  have hdet : LinearMap.det g = Algebra.norm ℤ (LinearMap.det f) := LinearMap.det_restrictScalars
  have hgi : Function.Injective g := hf
  let N : Submodule ℤ M := LinearMap.range g
  let e : M ≃ₗ[ℤ] N := LinearEquiv.ofInjective g hgi
  have key := Submodule.natAbs_det_equiv N e.toAddEquiv
  have hcomp : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e.toAddEquiv : M →+ N) = g := by
    ext x
    rfl
  rw [hcomp, hdet] at key
  rw [key]
  rfl
end LevelTowerAlt
