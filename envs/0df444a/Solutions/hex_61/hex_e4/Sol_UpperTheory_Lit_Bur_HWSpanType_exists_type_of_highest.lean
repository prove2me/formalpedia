-- Prove2me | solution 1 for UpperTheory.Lit.Bur.HWSpanType.exists_type_of_highest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:21:48.622077+00:00
-- url     : https://prove2.me/submissions/61096ad0-ff1b-4fe1-951a-6258720d9f9b

import Mathlib
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
import Definitions.hex_d6.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsWtOnIffOfTorus
import Definitions.hex_0c.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SetIntegralDifferentiability
import Definitions.hex_48.hex_20.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HWSpan
import Theorems.hex_10.hex_6c.Thm_UpperTheory_Lit_Bur_HWSpanType_Wt_weight_cdom_of_mem_kSpan
import Theorems.hex_8b.hex_63.Thm_UpperTheory_Lit_Bur_HWSpanType_Wt_mem_K_iff
import Theorems.hex_ad.hex_dc.Thm_UpperTheory_Lit_Bur_HWSpanType_Wt_exp_mem
import Theorems.hex_8f.hex_8f.Thm_UpperTheory_Lit_Bur_HWSpanType_Wt_isWtOn_of_isWeight
import Theorems.hex_61.hex_95.Thm_UpperTheory_Lit_Bur_HWSpanType_Wt_isWeight_of_isWtOn
import Theorems.hex_97.hex_55.Thm_UpperTheory_Lit_Bur_HWSpanType_Wt_stable_of_derived
import Theorems.hex_c6.hex_96.Thm_UpperTheory_Lit_Bur_HWSpanType_kStable_of_group
import Theorems.hex_63.hex_f5.Thm_UpperTheory_Lit_Bur_HWSpanType_coe_compress
import Theorems.hex_2f.hex_b6.Thm_Formalism_REAL_glRel_kRel
import Theorems.hex_44.hex_81.Thm_Formalism_REAL_isCompactInvariant_compactSpan
import Theorems.hex_34.hex_fa.Thm_Formalism_REAL_isUnitary_kUnit
import Theorems.hex_36.hex_5a.Thm_Formalism_REAL_kIrr
import Theorems.hex_77.hex_06.Thm_Formalism_REAL_mem_compactSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ContDiff Topology
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.HWSpanType
open PI.UpqRep UpperTheory.Lit.Bur.HWSpanType.Wt
variable {k : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {π : Matrix (Fin k) (Fin k) ℂ → (W →L[ℂ] W)}
namespace UpperTheory.Lit.Bur.HWSpanType
theorem _root_.solution [FiniteDimensional ℂ W] (hπ : IsURepOn (UJset (allPos k)) π)
    (E : Fin k → Fin k → Module.End ℂ W) (hgl : Formalism.REAL.GlRel E) (hun : Formalism.REAL.IsUnitary (allPos k) E)
    (hE : ∀ Z : Matrix (Fin k) (Fin k) ℂ, Zᴴ = -Z → ∀ v,
      HasDerivAt (fun t : ℝ => π (NormedSpace.exp ((t : ℂ) • Z)) v) (∑ a, ∑ b, Z a b • E a b v) 0)
    (u : Fin k → ℝ) (x : W) (hx : x ≠ 0) (hΛ : Formalism.REAL.KHighest (allPos k) E (lowK (allPos k) u) x) :
    IsHCTypeU k u (compress π (Formalism.REAL.kSpan (allPos k) E x)) := by
  set S := Formalism.REAL.kSpan (allPos k) E x with hSdef
  have hxm : x ∈ S := Formalism.REAL.mem_compactSpan x
  have hst := stable_of_derived hπ E hE S (Formalism.REAL.isCompactInvariant_compactSpan x)
  have hc : ∀ g ∈ UJset (allPos k), ∀ v : S, (compress π S g v : W) = π g v :=
    fun g hg v => coe_compress (hst g hg v v.2)
  have hone : (1 : Matrix (Fin k) (Fin k) ℂ) ∈ UJset (allPos k) := by
    simpa using exp_mem (Z := (0 : Matrix (Fin k) (Fin k) ℂ)) (by simp) 0
  have hmul : ∀ a ∈ UJset (allPos k), ∀ b ∈ UJset (allPos k), a * b ∈ UJset (allPos k) := fun a ha b hb =>
    (mem_K_iff _).1 (Kset_mul _ ((mem_K_iff _).2 ha) ((mem_K_iff _).2 hb))
  have hwt : ∀ (μ : Fin k → ℝ) (v : S), IsWtOn (Kset (allPos k)) (compress π S) μ v ↔
      IsWtOn (Kset (allPos k)) π μ (v : W) := by
    intro μ v
    refine forall_congr' fun θ => forall_congr' fun hθ => ?_
    rw [← hc _ ((mem_K_iff _).1 hθ), ← Submodule.coe_smul, Subtype.coe_inj]
  refine ⟨⟨⟨x, hxm⟩, 0, fun h => hx (congrArg Subtype.val h)⟩, inferInstance, ⟨⟨?_, ?_⟩, ?_, ?_⟩,
    inferInstance, fun _ _ _ _ => trivial, ?_, ?_, ?_⟩
  · ext v
    rw [hc _ hone, hπ.1.1]
    rfl
  · intro a ha b hb
    ext v
    rw [hc _ (hmul a ha b hb), hπ.1.2 a ha b hb, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hc _ ha, hc _ hb]
  · intro g hg v
    show ‖(compress π S g v : W)‖ = ‖(v : W)‖
    rw [hc g hg, hπ.2.1 g hg]
  · intro v
    exact S.orthogonalProjection.continuous.comp_continuousOn (hπ.2.2 v)
  · intro T _ hT
    have hT' : Formalism.REAL.KStable (allPos k) E (T.map S.subtype) := by
      refine kStable_of_group E hE _ ?_
      rintro g hg _ ⟨v, hv, rfl⟩
      exact ⟨_, hT g ((mem_K_iff g).2 hg) v hv, hc g hg v⟩
    rcases Formalism.REAL.kIrr W k (allPos k) E _ x inferInstance (Formalism.REAL.glRel_kRel _ E hgl)
      (Formalism.REAL.isUnitary_kUnit _ E hun) hΛ _ (Submodule.map_subtype_le S T) hT' with h | h
    · left
      exact (Submodule.eq_bot_iff _).2 fun y hy => Subtype.ext ((Submodule.mem_bot ℂ).1
        (h ▸ Submodule.mem_map_of_mem hy))
    · right
      apply Submodule.map_injective_of_injective S.injective_subtype
      rw [h, Submodule.map_subtype_top]
  · exact ⟨⟨x, hxm⟩, trivial, fun h => hx (congrArg Subtype.val h),
      (hwt _ _).2 (isWtOn_of_isWeight hπ E hE _ x hΛ.1)⟩
  · intro μ v _ hv hw
    exact weight_cdom_of_mem_kSpan k W E _ μ x v hgl hun hΛ v.2 (fun h => hv (Subtype.ext h))
      (isWeight_of_isWtOn E hE μ v ((hwt _ _).1 hw))
end UpperTheory.Lit.Bur.HWSpanType
