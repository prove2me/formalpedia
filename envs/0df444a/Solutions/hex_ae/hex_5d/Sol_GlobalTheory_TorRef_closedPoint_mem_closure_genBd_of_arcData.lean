-- Prove2me | solution 1 for GlobalTheory.TorRef.closedPoint_mem_closure_genBd_of_arcData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T09:48:34.439502+00:00
-- url     : https://prove2.me/submissions/9e832b43-2d42-449f-8846-27c90d12f719

import Mathlib
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_4e.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LatticeModelCharts
import Definitions.hex_eb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArcDataClosedPoint
import Theorems.hex_14.hex_7b.Thm_Formalism_DV_GaussP_maximalIdeal_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_20.hex_0c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Op_maximalIdeal_eq
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_47.hex_ac.Thm_GlobalTheory_OneBasis_ModelBasis_mem_maximalIdeal
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ad.hex_f7.Thm_GlobalTheory_Toroidal_mem_genBd_iff
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Z : Model Xo c (algebraMap (𝓞 c.F) c.F)), Z.N4 → ∀ (T : CDVR) (b : 𝓞 c.F →+* T.V) (ϖ : T.V) (a : ArcIn D l (algebraMap (𝓞 c.F) c.F) T.V b) (y : Sp T.V ⟶ Z.X), Irreducible ϖ → y ≫ Z.s = spMap b → Set.range (jK T.V ≫ y) ⊆ Set.range Z.j → Z.HasArcData a (Ideal.span {ϖ}) (RingHom.id T.V) ϖ y → y (closedPoint T.V) ∈ closure (genι Z '' (genBd Z : Set (gen Z))) := by
  intro E _ _ _ H D l Xo c Z hArc T b ϖ a y hϖ hys hj hA

  have hb : Function.Injective b := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra h0
    obtain ⟨d, hd⟩ := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 c.F) x
    have hn : Algebra.intNorm ℤ (𝓞 c.F) x ≠ 0 := Algebra.intNorm_ne_zero.2 h0
    have h1 : b (algebraMap ℤ (𝓞 c.F) (Algebra.intNorm ℤ (𝓞 c.F) x)) = 0 := by
      rw [hd, map_mul, hx, zero_mul]
    rw [eq_intCast, map_intCast, Int.cast_eq_zero] at h1
    exact hn h1
  have hm : ϖ ∈ maximalIdeal T.V := (mem_maximalIdeal ϖ).2 hϖ.not_isUnit
  have hT : IsDiscreteValuationRing T.V ∧ Irreducible ϖ ∧ IsAdicComplete (Ideal.span {ϖ}) T.V := by
    refine ⟨inferInstance, hϖ, ?_⟩
    rw [← hϖ.maximalIdeal_eq]
    infer_instance
  obtain ⟨χ, hχ, hlast⟩ := hArc T.V b ϖ a (Or.inr hT)
  obtain ⟨hχs, hχab, -, -⟩ := (hχ χ).1 rfl
  obtain ⟨ev, hevC, hevX⟩ := GlobalTheory.IndefiniteRowSideFullHecke.LatticeModelCharts.exists_evalU T.V ϖ hm
  have hy : spMap ev ≫ χ = y := hlast hϖ y ev hys hj hA hevC hevX

  let p : Sp (PowerSeries T.V) := (⟨Ideal.span {PowerSeries.X}, PowerSeries.span_X_isPrime⟩ : PrimeSpectrum _)
  let pt : Sp c.F := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum c.F)
  have hnab : χ p ∉ abLocus Z.t.G := fun h => (hχab p).1 h (Ideal.mem_span_singleton_self _)
  have hpt : Z.s (χ p) = spMap (algebraMap (𝓞 c.F) c.F) pt := by
    rw [← Scheme.Hom.comp_apply, hχs]
    refine PrimeSpectrum.ext ?_
    ext x
    change PowerSeries.C (b x) ∈ Ideal.span {PowerSeries.X} ↔ algebraMap (𝓞 c.F) c.F x ∈ (⊥ : Ideal c.F)
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, PowerSeries.constantCoeff_C, Ideal.mem_bot,
      map_eq_zero_iff _ hb, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 c.F) c.F)]
  obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := Z.s)
    (g := spMap (algebraMap (𝓞 c.F) c.F)) (χ p) pt hpt
  have hzb : z ∈ genBd Z := mem_genBd_iff.2 (by change (pullback.fst Z.s (spMap (algebraMap (𝓞 c.F) c.F))) z ∉ _; rw [hz1]; exact hnab)
  have hle : p ⤳ spMap ev (closedPoint T.V) := by
    refine (PrimeSpectrum.le_iff_specializes _ _).1 ?_
    change Ideal.span {PowerSeries.X} ≤ Ideal.comap ev (maximalIdeal T.V)
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change ev PowerSeries.X ∈ maximalIdeal T.V
    rw [hevX]
    exact hm
  rw [← hy]
  show χ (spMap ev (closedPoint T.V)) ∈ _
  exact (hle.map χ.continuous).mem_closed isClosed_closure (subset_closure ⟨z, hzb, hz1⟩)
end GlobalTheory.TorRef
