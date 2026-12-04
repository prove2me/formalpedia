-- Prove2me | solution 1 for GlobalTheory.CuspFamilyCompare.letters_tangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:24:44.10648+00:00
-- url     : https://prove2.me/submissions/f514ca44-33f3-4164-a7ac-0635b9d2666d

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
import Theorems.hex_c9.hex_22.Thm_GlobalTheory_CuspFamilyCompare_gtTanR_of_torus
import Theorems.hex_04.hex_de.Thm_GlobalTheory_CuspFamilyCompare_gtTanR_of_dsDiv
import Theorems.hex_ef.hex_d9.Thm_GlobalTheory_CuspFamilyCompare_isTangent_of_factor
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (c : Coeff l) (n' f : ℕ) (La : ℝ) (o : GlobalTheory.IndefiniteRowSideFullHecke.SemisimplePairingSeparation.CMObj Dw c) (a : GlobalTheory.IndefiniteRowSideFullHecke.SemisimplePairingSeparation.InputOver o) (th : a.D₀.P.L.Sec) (ψ : letI := H.starRing; a.D₀.P.A.left ⟶ o.xB.P.A.left) (ξ : Module.Dual ℤ a.D₀.X) (e : letI := H.starRing; ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR o.K₁)), (letI := H.starRing; LamObjGood o f La) → (letI := H.starRing; GlobalTheory.IndefiniteRowSideFullHecke.SemisimplePairingSeparation.IsSameAV a.D₀ th o.xB ψ) → GlobalTheory.IndefiniteRowSideFullHecke.SemisimplePairingSeparation.AreLetters n' o a ψ ξ e → ∀ τ k, GlobalTheory.ArcQ.GtTanR (e τ k) := by
  rintro E _ _ _ H Dw l c n' f La o a th ψ ξ e hg ⟨he, w, hp, -⟩ ⟨s, hs, h1, h2⟩ τ k
  letI := H.starRing
  have h₀ : IsGrpPullback a.D₀.P.A o.B.A (gmap o.K₁) (ψ ≫ o.φB) :=
    (hp.comp hg.2.2.2.1.1).congr (Category.id_comp _) rfl
  have hi : IsIsogSum o := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases hτ : τ (H.rt : E) = H.rt0
  · obtain ⟨m, hm⟩ := o.τΨ.surjective ⟨τ, hτ⟩
    obtain rfl : (o.τΨ m).1 = τ := congrArg Subtype.val hm
    obtain ⟨ε, a1, a2⟩ := h1 m
    obtain ⟨_ | i, rfl⟩ := ε.surjective k
    · exact gtTanR_of_torus a1
    · obtain ⟨v, b1, b2⟩ := a2 i
      have := hi.1 i
      exact gtTanR_of_dsDiv hs (isTangent_of_factor hg.2.2.2.2.1.1 h₀ (o.φΨ i) (o.xΨ.basis.1 m) b1) b2
  · obtain ⟨m, hm⟩ := o.τ'.surjective ⟨τ, hτ⟩
    obtain rfl : (o.τ' m).1 = τ := congrArg Subtype.val hm
    obtain ⟨ε, a1, a2⟩ := h2 m
    obtain ⟨_ | i, rfl⟩ := ε.surjective k
    · exact gtTanR_of_torus a1
    · obtain ⟨v, b1, b2⟩ := a2 i
      have := hi.2.1 i
      exact gtTanR_of_dsDiv hs (isTangent_of_factor hg.2.2.2.2.2.1.1 h₀ (o.φ' i) (o.x'.basis.1 m) b1) b2
end GlobalTheory.CuspFamilyCompare
