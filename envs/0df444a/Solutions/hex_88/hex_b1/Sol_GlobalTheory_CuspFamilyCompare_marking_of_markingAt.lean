-- Prove2me | solution 1 for GlobalTheory.CuspFamilyCompare.marking_of_markingAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:08:45.783487+00:00
-- url     : https://prove2.me/submissions/aef7c46e-7b63-42dc-a7c8-e7f19639f2b7

import Mathlib
import Definitions.hex_ff.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_PairingSsNu
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MonomialNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusToAbelianVarietyConst
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumArcLieBasis
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ab.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InputExistsOfMemberExists
import Theorems.hex_33.hex_f4.Thm_GlobalTheory_CuspFamilyCompare_isHolTo_ex
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_df.hex_ac.Thm_GlobalTheory_HolHom_isHolTo_ex
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.L2.Pj.abelian₂ Formalism.L2.LamCM Formalism.MainNotions Formalism.BasicNotions
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CuspFamilyCompare
namespace GlobalTheory.CuspFamilyCompare
theorem _root_.solution : ∀ (D : D7) (T : Core D) (j : ℕ) (σ : T.Q.c.F →+* ℂ) (k : (T.U j σ).Comp) (x : ((T.U j σ).X k).dom) (g : ℕ) (e : Fin g ≃ Σ τ : D.host.E →+* ℂ, Fin ((T.Q.Dw j).mult τ)) (t : (T.Q.Dw j).La → ((T.U j σ).X k).Λ), GlobalTheory.IndefiniteRowSideFullHecke.SemisimplePairingSeparation.IsMarkingAt (T.U j σ) k x e t → ∃ t' : (T.Q.Dw j).La →ₗ[𝓞 D.host.E] ((T.U j σ).X k).Λ, (∀ v, t' v = t v) ∧ GlobalTheory.IndefiniteRowSideFullHecke.MonomialNorms.IsMarking k x e t' := by
  rintro D T j σ k x g e t ⟨F, i, φ, Pm, -, hP, hper, hu, hd, ht⟩
  have hv : ∀ a, MonomialNorms.perVec (σ := σ) _ e x.1 (φ a : Fin D.R.r → D.host.E) = Pm a := fun a => funext fun m => (hP a m).symm
  have key : ∀ (y : Sp ℂ ⟶ (T.Q.Xo j).X) (h : y = F.u i Pm), ∃ ex : (Fin g → ℂ) → (Over.mk y ⟶ (T.Q.Xo j).univ.t.G),
      (∀ z, (ex z).left = (F.ex i Pm z).left) ∧ (∀ z w, ex (z + w) = ex z * ex w) ∧ (∀ z, ex z = 1 ↔ z ∈ Pm.range) ∧
      (∀ a, toUnit _ ≫ (T.Q.Xo j).univ.etaA a = ex ((T.Q.l.A : ℂ)⁻¹ • Pm (F.t i a))) ∧
      ∀ a ∈ T.Q.l.Mb.map (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) • (⊤ : Submodule (𝓞 D.host.E) (T.Q.Dw j).La),
        toUnit _ ≫ (T.Q.Xo j).univ.eta a = ex ((T.Q.l.M : ℂ)⁻¹ • Pm (F.t i a)) := by
    rintro _ rfl
    exact ⟨F.ex i Pm, fun _ => rfl, F.ex_add i Pm hper, F.ex_ker i Pm hper, F.ex_etaA i Pm hper, F.ex_eta i Pm hper⟩
  obtain ⟨ex, h1, h2, h3, h4, h5⟩ := key _ hu
  have h1' : (fun z => (ex z).left) = fun z => (F.ex i Pm z).left := funext h1
  refine ⟨φ.toLinearMap ∘ₗ F.t i, fun v => (ht v).symm, ex, h2, h1' ▸ isHolTo_ex F i hper, fun τ n => h1' ▸ hd τ n,
    fun z => (h3 z).trans ⟨?_, ?_⟩, fun a => (h4 a).trans (by rw [← hv]; rfl), fun a ha => (h5 a ha).trans (by rw [← hv]; rfl)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨φ a, (φ a).2, (hv a).symm⟩
  · rintro ⟨v, hv', rfl⟩
    obtain ⟨a, ha⟩ := φ.surjective ⟨v, hv'⟩
    exact ⟨a, by rw [← hv, ha]⟩
end GlobalTheory.CuspFamilyCompare
