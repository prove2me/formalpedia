-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisTF.hms_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:03:04.825681+00:00
-- url     : https://prove2.me/submissions/5a503ce5-5307-4b81-8e76-3b27edb8a95f

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_02.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdFunHasCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical ContDiff
set_option synthInstance.maxSize 1000
namespace GlobalTheory.CompanionTheory.EisTF
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
private theorem homeomorphMixedSpace_apply_eq_ringEquiv (x : InfiniteAdeleRing k) :
    homeomorphMixedSpace k x = InfiniteAdeleRing.ringEquiv_mixedSpace k x := by
  rfl
variable {ι' : Type}
end GlobalTheory.CompanionTheory.EisTF
end
end

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical ContDiff
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTF
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.CompanionTheory.EisTF
theorem _root_.solution : homeomorphMixedSpace k (1 : InfiniteAdeleRing k) = 1 := by
  rw [homeomorphMixedSpace_apply_eq_ringEquiv, map_one]
end GlobalTheory.CompanionTheory.EisTF
