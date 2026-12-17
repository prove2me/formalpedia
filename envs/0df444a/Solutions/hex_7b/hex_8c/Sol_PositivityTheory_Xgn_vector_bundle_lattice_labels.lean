-- Prove2me | solution 1 for PositivityTheory.Xgn.vector_bundle_lattice_labels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:42:26.485992+00:00
-- url     : https://prove2.me/submissions/f81aa67b-a841-4ebb-92c4-7e6fad29d7f5

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_dc.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeDedekindTwist
import Definitions.hex_1c.hex_df.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_VectorBundleLatticeLabels
import Theorems.hex_52.hex_f0.Thm_PositivityTheory_Xgn_VectorBundleLabels_finrank_eq_of_isVB
import Theorems.hex_7b.hex_2e.Thm_PositivityTheory_Xgn_VectorBundleLabels_isVBOn_of_eqOn
import Theorems.hex_f3.hex_9a.Thm_PositivityTheory_Xgn_VectorBundleLabels_normalCpt_of_isCptGen
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_de.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_HcVb_integers_regular
import Theorems.hex_3f.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_HcVb_isVBOn_of_isVB
import Theorems.hex_b1.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_HcVb_lat_stable
import Theorems.hex_f6.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_HcVb_unitAt_discr
import Theorems.hex_33.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Lat_patch_of_not
import Theorems.hex_04.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Lat_patch_of_unique
import Theorems.hex_07.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_inFibre_unique
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_b5.hex_f0.Thm_GlobalTheory_T_label_embedding_injective
import Theorems.hex_fa.hex_f5.Thm_GlobalTheory_T_lattice_eigen_vector_bundle
import Theorems.hex_db.hex_36.Thm_GlobalTheory_T_lie_omega_lattice_vector_bundle
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O₀ : Type) [CommRing O₀] (β : O₀ →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (p : ℕ) [Fact p.Prime], p ∈ S → ¬ (p : ℤ) ∣ NumberField.discr E → (∀ (t : CMType H ⊕ CMType H) (q : Cpt 𝔐.ξ), (∀ r : ℕ, r.Prime → ¬ InFibre 𝔐.ξ r q) → 𝔐.HT p t q = 𝔐.dR t q) → ∀ t : CMType H ⊕ CMType H, (𝔐.dR t).IsVBOn (overPrime 𝔐.ξ p) (labelRk D t) (𝔐.Vgen t) ∧ (𝔐.HT p t).IsVBOn (overPrime 𝔐.ξ p) (labelRk D t) (𝔐.Vgen t) := by
  intro E _ _ _ H D l Xo c O₀ _ β Y S Ω _ K _ J y 𝔐 p hpp hpS hdisc hgenf t
  classical
  have hp : p.Prime := hpp.out
  haveI : CharZero Ω := charZero_of_injective_ringHom 𝔐.cst.injective
  have hgen : IsCptGen 𝔐.ξ := 𝔐.tie.gen
  have hN : Flat.NormalCpt 𝔐.ξ := PositivityTheory.Xgn.VectorBundleLabels.normalCpt_of_isCptGen hgen 𝔐.normal
  have hvb : (𝔐.V t).IsVB (labelRk D t) (𝔐.Vgen t) := 𝔐.vb t
  refine ⟨?_, ?_⟩
  · have hsm : Smooth 𝔐.t.G.hom := 𝔐.t.semi.smooth
    obtain ⟨hLat, -⟩ := GlobalTheory.T.lie_omega_lattice_vector_bundle 𝔐.X Ω 𝔐.ξ 𝔐.t.G 𝔐.Li 𝔐.M hgen hsm
    obtain ⟨hinj, hcard⟩ := GlobalTheory.T.label_embedding_injective E H l c
    have hσinj : Function.Injective 𝔐.emb := fun a b hab =>
      hinj (RingHom.ext fun x => 𝔐.cst.injective (RingHom.congr_fun hab x))
    letI : Fintype (CMType H ⊕ CMType H) := by
      haveI : Finite (CMType H ⊕ CMType H) := Nat.finite_of_card_ne_zero (by
        rw [hcard]; exact Module.finrank_pos.ne')
      exact Fintype.ofFinite _
    have h := (GlobalTheory.T.lattice_eigen_vector_bundle 𝔐.X Ω 𝔐.ξ 𝔐.Li E 𝔐.ρ 𝔐.M.lat (overPrime 𝔐.ξ p) (Module.finrank Ω 𝔐.Li)
      (CMType H ⊕ CMType H) 𝔐.emb hgen hσinj (by rw [← Nat.card_eq_fintype_card]; exact hcard)
      (HcVb.isVBOn_of_isVB hLat _)
      (fun q _ a e he => by
        haveI := 𝔐.t.act.hom a
        exact HcVb.lat_stable 𝔐.M (𝔐.t.act.act a) (𝔐.ρ a) (𝔐.act a) q e he)
      (fun q _ s' a => HcVb.integers_regular hN _ q a)
      (fun q hq => HcVb.unitAt_discr fun r hr hd =>
        not_not.1 (hq r hr fun e => hdisc (e ▸ hd)))).1 t
    have hrk : Module.finrank Ω (eigSp 𝔐.ρ (𝔐.emb t)) = labelRk D t :=
      PositivityTheory.Xgn.VectorBundleLabels.finrank_eq_of_isVB hvb ⟨genPt 𝔐.ξ, specializes_rfl⟩
    rw [hrk] at h
    exact h
  · refine PositivityTheory.Xgn.VectorBundleLabels.isVBOn_of_eqOn hvb fun q hq => ?_
    by_cases hf : InFibre 𝔐.ξ p q
    · exact (Lat.patch_of_unique S (𝔐.dR t) (fun p => 𝔐.HT p t) hpS hf
        fun p' hp' h' => inFibre_unique hp (𝔐.S_prime _ hp') hf h').symm
    · have hno : ∀ r : ℕ, r.Prime → ¬ InFibre 𝔐.ξ r q := fun r hr => by
        by_cases e : r = p
        · exact e ▸ hf
        · exact hq r hr e
      rw [hgenf t q hno]
      exact (Lat.patch_of_not S (𝔐.dR t) (fun p => 𝔐.HT p t) fun r hr => hno r (𝔐.S_prime r hr)).symm
end PositivityTheory.Xgn
