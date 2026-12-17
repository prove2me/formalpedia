-- Prove2me | solution 1 for GlobalTheory.FlagQ.geometricallyConnected_genericFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:07:51.970405+00:00
-- url     : https://prove2.me/submissions/febd4788-9047-4190-b56b-f463cc8dbe64

import Mathlib
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_aa.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyGeometricallyConnected
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_55.hex_17.Thm_GlobalTheory_FlagZ_isProjOver_str
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_bc.hex_5b.Thm_GlobalTheory_PPAS_IsHodge_flat
import Theorems.hex_59.hex_4f.Thm_GlobalTheory_RatPointConn_geometricallyConnected_of_ratPoint
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open CategoryTheory.Limits
open GlobalTheory GlobalTheory.FlagQ
namespace GlobalTheory.FlagQ
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (N : ℕ),
    GeometricallyConnected (pullback.snd (GlobalTheory.FlagZ.flStr ι N) (spMap (algebraMap ℤ ℚ))) := by
  intro ι _ N
  set f := GlobalTheory.FlagZ.flStr ι N with hf
  set g : Sp ℚ ⟶ Sp ℤ := spMap (algebraMap ℤ ℚ) with hg
  have hP : IsProper f := by
    obtain ⟨M, i, hi, e⟩ := GlobalTheory.FlagZ.isProjOver_str (ι := ι) (N := N) Prod.fst Prod.snd
    have := ReciprocityTheory.ChartRestriction.G.Geo.Tor.isProper_str ℤ M
    change IsProper (GlobalTheory.FlagZ.str Prod.fst Prod.snd)
    rw [← e]; infer_instance
  have hb : IsPreimmersion g :=
    IsPreimmersion.of_isLocalization (R := CommRingCat.of ℤ) (S := ℚ) (nonZeroDivisors ℤ)
  have hbf : Flat g := by
    rw [hg, Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℚ (nonZeroDivisors ℤ))
  have h1 : IsPreimmersion (pullback.fst f g) :=
    MorphismProperty.of_isPullback (P := @IsPreimmersion) (IsPullback.of_hasPullback _ _).flip hb

  let x : Sp ℚ ⟶ GlobalTheory.FlagZ.Fl ι N := GlobalTheory.FlagZ.flagPt Prod.fst Prod.snd (fun _ => (1 : GL (Fin N) ℚ))
  have hx : x ≫ f = g := GlobalTheory.FlagZ.toZ_ext _ _
  let s : Sp ℚ ⟶ pullback f g := pullback.lift x (𝟙 _) (by rw [hx, Category.id_comp])

  let ξ := genericPoint (GlobalTheory.FlagZ.Fl ι N)
  let y : Sp ℚ := IsLocalRing.closedPoint ℚ
  have hξ : f ξ ∈ Set.range g := by
    have h0 : ξ ⤳ x y := (genericPoint_spec (GlobalTheory.FlagZ.Fl ι N)).specializes (Set.mem_univ _)
    have h2 : f ξ ⤳ g y := by
      have := h0.map f.continuous
      rwa [← Scheme.Hom.comp_apply, hx] at this
    obtain ⟨z, -, hz⟩ := Flat.generalizingMap g h2
    exact ⟨z, hz⟩
  have hS : _root_.IsPreconnected (Set.range (pullback.fst f g)) := by
    rw [Scheme.Pullback.range_fst]
    refine (IsIrreducible.isConnected (isIrreducible_iff_closure.1 ?_)).isPreconnected
    have : closure (f ⁻¹' Set.range g) = Set.univ :=
      have hcl : closure ({ξ} : Set (GlobalTheory.FlagZ.Fl ι N)) = Set.univ := genericPoint_spec (GlobalTheory.FlagZ.Fl ι N)
      Set.eq_univ_of_univ_subset (hcl ▸ closure_mono (Set.singleton_subset_iff.2 hξ))
    rw [this]
    exact IrreducibleSpace.isIrreducible_univ _
  have hC : ConnectedSpace ↥(Limits.pullback f g) := by
    have hp : PreconnectedSpace ↥(Limits.pullback f g) := ⟨by
      rw [← (pullback.fst f g).isEmbedding.isInducing.isPreconnected_image, Set.image_univ]
      exact hS⟩
    exact { toPreconnectedSpace := hp, toNonempty := ⟨s y⟩ }
  exact GlobalTheory.RatPointConn.geometricallyConnected_of_ratPoint ℚ (Over.mk (pullback.snd f g))
    (inferInstanceAs (LocallyOfFiniteType (pullback.snd f g)))
    (inferInstanceAs (QuasiCompact (pullback.snd f g))) hC ⟨Over.homMk s (pullback.lift_snd _ _ _)⟩
end GlobalTheory.FlagQ
