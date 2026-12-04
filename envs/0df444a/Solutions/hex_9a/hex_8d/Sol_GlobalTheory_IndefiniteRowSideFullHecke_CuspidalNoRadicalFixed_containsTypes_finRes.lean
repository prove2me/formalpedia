-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CuspidalNoRadicalFixed.containsTypes_finRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:02:00.676878+00:00
-- url     : https://prove2.me/submissions/b9d94bdf-563c-4364-83f9-a692923f3373

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_b9.hex_30.Thm_GlobalTheory_AutMult_contains_iff
import Theorems.hex_1f.hex_0a.Thm_GlobalTheory_AutMult_mem_homTensor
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.Cusp GlobalTheory.AutMult
open GlobalTheory.Orb (TypeDataG CcGA ResF)
open GlobalTheory.PRep (IsAdmissible fixed)
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CuspidalNoRadicalFixed
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
omit [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
namespace GlobalTheory.IndefiniteRowSideFullHecke.CuspidalNoRadicalFixed
theorem _root_.solution {H X W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GfC V) W}
    {δ : GinfC V →* (X →L[ℂ] X)} {π : GA D V →* (H →L[ℂ] H)} {U : Submodule ℂ H} (h : IsCopyFinInf V σ δ π U)
    {T : TypeDataG V} (hT : ContainsTypes T σ) : ContainsTypes T (finRes π) := fun v => by
  obtain ⟨Φ, hΦ, hi, -⟩ := h
  obtain ⟨f, h0, e⟩ := contains_iff.1 (hT v)
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 h0
  have h1 : Φ (f z) ≠ 0 := fun h => hz (hi (h.trans (map_zero Φ).symm))
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 h1
  refine contains_iff.2 ⟨(ContinuousLinearMap.apply ℂ H y).toLinearMap ∘ₗ Φ ∘ₗ f, DFunLike.ne_iff.2 ⟨z, hy⟩,
    fun g x => ?_⟩
  exact (congrArg (fun w => Φ w y) (e g x)).trans ((mem_homTensor.1 hΦ).2.1 _ _ y)
end GlobalTheory.IndefiniteRowSideFullHecke.CuspidalNoRadicalFixed
