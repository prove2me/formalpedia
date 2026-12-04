-- Prove2me | solution 1 for GlobalTheory.AbLocusOpen.isProper_of_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:50:18.282463+00:00
-- url     : https://prove2.me/submissions/49f9e7dc-5c13-45ad-8c99-bfc5e99c727b

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_d6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionMulCardToricTorsion
import Definitions.hex_9b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnramifiedExtTorsionPointsGoodReduction
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_80.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProperOfSubsingleton
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLocusOpen
namespace GlobalTheory.AbLocusOpen
theorem _root_.solution {K : Type} [Field K] (G : Over (Sp K)) [GrpObj G] (T : TorusExtension G)
    (hT : Subsingleton T.X) : IsProper G.hom := by
  letI := T.addCommGroup
  letI := T.grpB
  have := T.q_hom
  have := T.i_hom
  have := T.q_flat
  have := T.q_surjective
  have := T.q_quasiCompact
  have hp := T.isKernel
  have : Mono T.q := ⟨fun {Y} x y hxy => by
    have h1 : (x * y⁻¹) ≫ T.q = toUnit _ ≫ η[T.B] := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, hxy, mul_inv_cancel]
      rfl
    have h2 : hp.lift _ _ h1 = 1 := (GlobalTheory.splitTorusPointsEquiv (Sp K) T.X Y).injective (Subsingleton.elim _ _)
    have h3 := hp.lift_fst _ _ h1
    rw [h2, MonObj.one_comp] at h3
    exact mul_inv_eq_one.1 h3.symm⟩
  have : Mono T.q.left := inferInstanceAs (Mono ((Over.forget _).map T.q))
  have : EffectiveEpi T.q.left := inferInstance
  have : IsIso T.q.left := isIso_of_mono_of_strongEpi _
  have := T.isAbelian.proper
  rw [← Over.w T.q]
  infer_instance
end GlobalTheory.AbLocusOpen
