-- Prove2me | solution 1 for RootFieldNumerics.RF.Pt.normalCpt_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:54:30.412152+00:00
-- url     : https://prove2.me/submissions/1bbd2911-c261-4cb2-9378-0a437355bd79

import Definitions.hex_02.hex_79.Def_Development_WeilBound_CoreStatements_FlagImmersions_FibSandwich
import Definitions.hex_61.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_PrimeIdealOfFromSpec
import Definitions.hex_e7.hex_08.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsPoint
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Definitions.hex_cc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrModelOfNumberFieldPlace
import Definitions.hex_b4.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueValuationRingLift
import Definitions.hex_11.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtCompLocalHom
import Definitions.hex_95.hex_0e.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsLiftGenFibre
import Theorems.hex_8b.hex_ff.Thm_RootFieldNumerics_RF_Pt_exists_frac
import Theorems.hex_fc.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_ChartFin_genMap_germ
import Theorems.hex_8a.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_CoordLoc_genMap_germ
import Theorems.hex_7c.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_CptModel_exists_frac
import Theorems.hex_fd.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptIn_Intr_genMap_germ
import Theorems.hex_ad.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_ProjCoord_chart
import Theorems.hex_91.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_RegAtRing_genMap_germ
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_e1.hex_04.Thm_SheetDecomposition_BBase_chart
import Theorems.hex_0d.hex_27.Thm_SheetDecomposition_BBase_exists_frac
import Theorems.hex_fe.hex_34.Thm_SheetDecomposition_BBase_genMap_germ
import Theorems.hex_8d.hex_fd.Thm_SheetDecomposition_BBase_mem_regAt_gen
import Theorems.hex_28.hex_83.Thm_SheetDecomposition_BBase_unitAt_ev_iff
import Theorems.hex_ad.hex_ea.Thm_SheetDecomposition_ChartForm_genMap_germ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open RootFieldNumerics RootFieldNumerics.RF
open RootFieldNumerics.RF.Pt
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace RootFieldNumerics.RF.Pt
theorem _root_.solution {κ : Type} {x : κ → Ω} (hT : CoordTie ℤ ξ x)
    (hX : ∀ q : X, IsDomain (X.presheaf.stalk q) ∧ IsIntegrallyClosed (X.presheaf.stalk q)) : NormalCpt ξ := by
  intro p a ha
  have hξ := hT.gen
  obtain ⟨hd, hc⟩ := hX p.1
  letI : Algebra (X.presheaf.stalk p.1) Ω := (genMap ξ p).toAlgebra
  have hinj : Function.Injective (algebraMap (X.presheaf.stalk p.1) Ω) := hξ.inj p
  haveI : FaithfulSMul (X.presheaf.stalk p.1) Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : IsFractionRing (X.presheaf.stalk p.1) Ω := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨c, hc⟩ := hT.cover p
    obtain ⟨U, hU, hg, hm, -, -⟩ := SheetDecomposition.BBase.chart hT c hc.1
    have hp : p.1 ∈ U := (hm _).2 ⟨p.2, hc⟩
    obtain ⟨s, t, ht, e⟩ := SheetDecomposition.BBase.exists_frac hU ⟨genPt ξ, specializes_rfl⟩ hg hg (SheetDecomposition.BBase.mem_regAt_gen hξ z)
    have h0 := ((SheetDecomposition.BBase.unitAt_ev_iff hξ hU ⟨genPt ξ, specializes_rfl⟩ hg hg t).2 ht).1
    refine ⟨X.presheaf.germ U p.1 hp s, X.presheaf.germ U p.1 hp t, ?_⟩
    show z = genMap ξ p _ / genMap ξ p _
    rw [SheetDecomposition.BBase.genMap_germ p U hp hg, SheetDecomposition.BBase.genMap_germ p U hp hg, ← e, mul_div_cancel_left₀ _ h0]
  letI : Algebra (X.presheaf.stalk p.1) (regAt ξ p) := (genMap ξ p).rangeRestrict.toAlgebra
  haveI : IsScalarTower (X.presheaf.stalk p.1) (regAt ξ p) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral (X.presheaf.stalk p.1) (regAt ξ p) :=
    Algebra.IsIntegral.of_surjective (R := X.presheaf.stalk p.1) (A := X.presheaf.stalk p.1)
      (Algebra.ofId _ _) (genMap ξ p).rangeRestrict_surjective
  obtain ⟨b, hb⟩ := (IsIntegrallyClosed.isIntegral_iff (R := X.presheaf.stalk p.1) (K := Ω)).1
    (isIntegral_trans (R := X.presheaf.stalk p.1) (A := regAt ξ p) a ha)
  exact ⟨b, hb⟩
end RootFieldNumerics.RF.Pt
