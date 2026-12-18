-- Prove2me | solution 1 for GlobalTheory.FamPull.fam_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:21:18.916558+00:00
-- url     : https://prove2.me/submissions/e079ddcd-eb47-46aa-a728-97abecfbae31

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_93.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecScalOneVal
import Theorems.hex_85.hex_7b.Thm_GlobalTheory_FamPull_exists_famDown
import Theorems.hex_ee.hex_e9.Thm_GlobalTheory_FamPull_phiRel_down
import Theorems.hex_c6.hex_17.Thm_GlobalTheory_FamPull_fam_down_unique
import Theorems.hex_50.hex_d0.Thm_GlobalTheory_FamPull_fam_up_unique
import Theorems.hex_52.hex_5f.Thm_GlobalTheory_FamPull_up_add
import Theorems.hex_9f.hex_33.Thm_GlobalTheory_FamPull_up_smul
import Theorems.hex_fe.hex_fa.Thm_GlobalTheory_FamPull_secScal_down
import Theorems.hex_a7.hex_4f.Thm_GlobalTheory_FamPull_txFrame_pull
import Theorems.hex_fa.hex_4b.Thm_GlobalTheory_FamPull_exists_lineDown
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_20.hex_fe.Thm_GlobalTheory_ArcPull_eq_pullQk_iff
import Theorems.hex_14.hex_78.Thm_GlobalTheory_ArcPull_exists_famUp
import Theorems.hex_71.hex_54.Thm_GlobalTheory_ArcPull_exists_isFibreIso
import Theorems.hex_0a.hex_9d.Thm_GlobalTheory_ArcPull_exists_lineUp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_72.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isSmul_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.FamPull
open GlobalTheory.ArcPull ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.FamPull
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (D : DegData R (maximalIdeal R)) (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W] (φ : R →+* W) (D' : DegData W (maximalIdeal W)) (hD : IsPullDeg φ D.toPre D'.toPre) (F : Type) [Field F] [Algebra (FractionRing R) F] [Algebra (FractionRing W) F], (∀ r, algebraMap (FractionRing R) F (algebraMap R _ r) = algebraMap (FractionRing W) F (algebraMap W _ (φ r))) → ∀ k : ℕ, ∃ Φ : Fam D.toPre F k → Fam D'.toPre F k, Function.Bijective Φ ∧ (∀ s s' s'' : Fam D.toPre F k, (∀ α i, (s''.s α).f i = (s.s α).f i + (s'.s α).f i) → ∀ α i, ((Φ s'').s α).f i = ((Φ s).s α).f i + ((Φ s').s α).f i) ∧ (∀ (c : F) (s s' : Fam D.toPre F k), Fam.IsSmul D.toPre F c s s' → Fam.IsSmul D'.toPre F c (Φ s) (Φ s')) ∧ (∀ (s : Fam D.toPre F k) (F₀ : IntFam (maximalIdeal R) D.toPre k), F₀.Over s → ∀ f' : ∀ x, D'.toPre.SecB k x, (∀ x, PullB hD x (F₀.f (hD.xe x)) (f' x)) → ∀ x, GeneratorPullback.SecScal D'.toPre.P.L (DegPre.famφ D'.toPre F x) (DegPre.famε k) ((Φ s).s x) (D'.toPre.famφB x) (DegPre.famε k) (f' x) (DegPre.prB D'.toPre F).left 1) ∧ (∀ p : QkPt D.toPre F k, ∃ p' : QkPt D'.toPre F k, p'.y = hD.xe.symm p.y ∧ IsPullGtF φ hD F p.g p'.g) ∧ ∀ (p : QkPt D.toPre F k) (p' : QkPt D'.toPre F k), p'.y = hD.xe.symm p.y → IsPullGtF φ hD F p.g p'.g → ((∃ w', GlobalTheory.UT.TXFrame k p' w') → ∃ w, GlobalTheory.UT.TXFrame k p w) ∧ ∀ w, GlobalTheory.UT.TXFrame k p w → ∃ w', GlobalTheory.UT.TXFrame k p' w' ∧ ∀ s s' : Fam D.toPre F k, PhiRel D.toPre F k p w s s' → PhiRel D'.toPre F k p' w' (Φ s) (Φ s') := by
  intro R _ _ _ D W _ _ _ φ D' hD F _ _ _ hF k
  have hF : Compat φ F := hF
  obtain ⟨κ, κ', hκ⟩ := exists_isFibreIso hD hF
  choose Φ hΦ using exists_famDown hκ hF (k := k)
  refine ⟨Φ, ⟨fun s t e => fam_up_unique hκ (hΦ s) (e ▸ hΦ t), fun s' => ?_⟩, fun s s' s'' h α i => ?_,
    fun c s s' h => ?_, fun s F₀ h f' hf x => secScal_down hκ (hΦ s x _ rfl) (hf x) (h _), fun p => ?_,
    fun p p' hy hg => ⟨?_, fun w hw => ?_⟩⟩
  · obtain ⟨s, hs⟩ := exists_famUp hκ hF s'
    exact ⟨s, fam_down_unique (hΦ s) hs⟩
  · obtain rfl : s'' = s + s' := fam_ext h
    rw [fam_down_unique (hΦ (s + s')) (up_add (hΦ s) (hΦ s'))]
    rfl
  · obtain rfl := (isSmul_iff _ _ _).1 h
    exact (isSmul_iff _ _ _).2 (fam_down_unique (hΦ (c • s)) (up_smul hκ c (hΦ s)))
  · exact ⟨_, (eq_pullQk_iff hD GlobalTheory.globalFns_holds hF D.tau_bimult D'.tau_bimult p _).1 rfl⟩
  · rintro ⟨w', hw'⟩
    obtain ⟨w, hw, vw⟩ := exists_lineUp hD hF hg.1 w' hw'.1
    exact ⟨w, (txFrame_pull hF hy hg hw hw'.1 vw).2 hw'⟩
  · obtain ⟨w', hw', vw⟩ := exists_lineDown hD hF hg.1 w hw.1
    exact ⟨w', (txFrame_pull hF hy hg hw.1 hw' vw).1 hw, fun s s' => phiRel_down hκ hF hy hg vw (hΦ s) (hΦ s')⟩
end GlobalTheory.FamPull
