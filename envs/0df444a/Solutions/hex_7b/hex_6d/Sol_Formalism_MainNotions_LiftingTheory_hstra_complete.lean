-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.hstra_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:05:59.007126+00:00
-- url     : https://prove2.me/submissions/d18d3831-499c-4025-88de-a35f2c7efec3

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_54.hex_fb.Thm_Formalism_MainNotions_LiftingTheory_liftb_neZero
import Theorems.hex_bb.hex_a1.Thm_Formalism_MainNotions_LiftingTheory_lifta_ring_of
import Theorems.hex_48.hex_9d.Thm_Formalism_MainNotions_LiftingTheory_hstra_abs
import Theorems.hex_18.hex_1f.Thm_P2M_Formalism_MainNotions_LiftingTheory_hstra__bij_33cb2d4f9322
import Theorems.hex_a2.hex_ce.Thm_Formalism_MainNotions_LiftingTheory_hstra_mem_I_pow
import Theorems.hex_6a.hex_2c.Thm_Formalism_MainNotions_LiftingTheory_hstra_mem_IA_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n)
    [IsAdicComplete (maximalIdealPowerSeries O PD.p) (PowerSeries O)] (h9 : P9π₀ W) (T : LocLat G Qp LL O)
    (hm : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀) : lifta_Complete W T := by
  have := liftb_neZero W
  obtain ⟨⟨r, b, hb, huniq, hΔ⟩, -⟩ := hm
  refine ⟨hstraI W h9, ?_, ?_, ?_⟩
  · intro h
    have e : (⟨qp W, h⟩ : ↥W.AΔ) = ⟨W.π₀, h9.1⟩ + ((PD.p : ℕ) : ↥W.AΔ) := by
      apply Subtype.ext
      simp [qp]
    rw [e]
    exact Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  · have hle : hstraI W h9 ≤ Ideal.comap (lifta_φ₀ W) (hstraI W h9) := by
      conv_lhs => unfold hstraI
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · show lifta_φ₀ W ((PD.p : ℕ) : ↥W.AΔ) ∈ hstraI W h9
        rw [map_natCast]
        exact Ideal.subset_span (by simp)
      · show lifta_φ₀ W ⟨W.π₀, h9.1⟩ ∈ hstraI W h9
        obtain ⟨t, ht, hφ⟩ := (lifta_ring_of W h9).φπ
        have hq : qp W ∈ W.AΔ := W.AΔ.add_mem h9.1 (natCast_mem _ _)
        have e : lifta_φ₀ W ⟨W.π₀, h9.1⟩ =
            (⟨qp W, hq⟩ ^ (PD.p - 1) * ⟨t, ht⟩ : ↥W.AΔ) * ⟨W.π₀, h9.1⟩ := by
          apply Subtype.ext
          refine Eq.trans hφ ?_
          simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
          ring
        rw [e]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    exact fun a ha => hle ha
  · refine hstra_abs (lifta_N W T) (hstraΘ W h9 : LetA O n →+* ↥W.AΔ) (hstraΘ_bij W h9) (hstraI W h9)
      (maximalIdealPowerSeries O PD.p) (fun k a => ?_) b hb (fun a ha => ?_) (fun x hx => ?_)
    · rw [hstra_mem_I_pow]
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact ⟨f, (hstra_mem_IA_pow PD.p k f).1 hf, rfl⟩
      · rintro ⟨f, hf, rfl⟩
        exact ⟨f, (hstra_mem_IA_pow PD.p k f).2 hf, rfl⟩
    · have h0 : (0 : W.DD T) = ∑ j, ((a j : ↥W.AΔ) : LetA O n) • b j := ha.symm
      have h00 : (0 : W.DD T) = ∑ j, ((fun _ => 0 : Fin r → LetA O n) j) • b j := by simp
      have h1 := (huniq 0 (W.N T).zero_mem).unique h0 h00
      funext j
      exact Subtype.ext (congrFun h1 j)
    · obtain ⟨a, ha, hxa⟩ := hΔ x hx
      exact ⟨fun j => ⟨a j, ha j⟩, hxa⟩
end Formalism.MainNotions.LiftingTheory
