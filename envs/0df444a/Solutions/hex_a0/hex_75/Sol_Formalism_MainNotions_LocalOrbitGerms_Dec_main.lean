-- Prove2me | solution 1 for Formalism.MainNotions.LocalOrbitGerms.Dec.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:40:51.431189+00:00
-- url     : https://prove2.me/submissions/f71dc9ce-d0c7-4521-84d2-b862b5be33cf

import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Definitions.hex_14.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqZeroOfIdealCompact
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_f8.hex_ea.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsIntOfLatOfLe
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_e6.hex_91.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_ExistsContinuousLowerUpperEntry
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Theorems.hex_f5.hex_f4.Thm_Formalism_MainNotions_LocalOrbitGerms_Grp_isUpUni_mk
import Theorems.hex_9c.hex_8f.Thm_Formalism_MainNotions_LocalOrbitGerms_Grp_isLowUni_mk
import Theorems.hex_cf.hex_ac.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_tri_PL
import Theorems.hex_4f.hex_5b.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_tri_PU
import Theorems.hex_cc.hex_97.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_isLowUni_mk
import Theorems.hex_48.hex_16.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_isUpUni_mk
import Theorems.hex_1a.hex_2b.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_prodEquiv
import Theorems.hex_38.hex_24.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_conj_mk
import Theorems.hex_4f.hex_a2.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_sLow_eq_sUp_conj
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_d4.hex_1f.Thm_Formalism_DoubleCosetMeasures_P_Phase_pt_mul_ptI
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MeasureTheory Matrix Formalism.DoubleCosetMeasures
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalOrbitGerms
open Formalism.MainNotions.LocalOrbitGerms.Dec
namespace Formalism.MainNotions.LocalOrbitGerms.Dec
theorem _root_.solution (hS : TriangularShearMeasurePreserving) (hM : CoordinateMergeMeasurable) : OrbitParametrisationsAgree := by
  intro K _ _ _ _ _ _ μ _ _ s t sb hsb G
  have hor1 : ∀ p : Fin s.sum × Fin s.sum, PL s.sum p → PW sb p ∨ PV sb p := by
    intro p hp
    cases h : sb p.1 p.2
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  have hd1 : ∀ p : Fin s.sum × Fin s.sum, PW sb p → ¬ PV sb p := fun p h1 h2 =>
    Bool.false_ne_true (h1.2.symm.trans h2.2)
  have hor2 : ∀ p : Fin s.sum × Fin s.sum, PU s.sum p → PUV sb p ∨ PN sb p := by
    intro p hp
    cases h : sb p.1 p.2
    · exact Or.inr ⟨hp, h⟩
    · exact Or.inl ⟨hp, h⟩
  have hd2 : ∀ p : Fin s.sum × Fin s.sum, PUV sb p → ¬ PN sb p := fun p h1 h2 =>
    Bool.false_ne_true (h2.2.symm.trans h1.2)
  obtain ⟨a, ham, ha⟩ := prodEquiv (P := PL s.sum) (Q₁ := PW sb) (Q₂ := PV sb) hS hM μ tri_PL
    (fun p hp => hp.1) (fun p hp => hp.1) hor1 hd1
  obtain ⟨b, hbm, hb⟩ := prodEquiv (P := PU s.sum) (Q₁ := PUV sb) (Q₂ := PN sb) hS hM μ tri_PU
    (fun p hp => hp.1) (fun p hp => hp.1) hor2 hd2
  have hR : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => K) (revEquiv hsb))
      (Measure.pi fun _ : {p // PV sb p} => μ) (Measure.pi fun _ : {p // PUV sb p} => μ) := by
    first
      | exact measurePreserving_piCongrLeft (fun _ : {p // PUV sb p} => μ) (revEquiv hsb)
      | exact measurePreserving_piCongrLeft (fun _ => K) (fun _ : {p // PUV sb p} => μ) (revEquiv hsb)
  have hB2 : MeasurePreserving (((MeasurableEquiv.piCongrLeft (fun _ => K) (revEquiv hsb)).prodCongr
        (MeasurableEquiv.refl ({p // PN sb p} → K))).trans b)
      ((Measure.pi fun _ : {p // PV sb p} => μ).prod (Measure.pi fun _ : {p // PN sb p} => μ))
      (Measure.pi fun _ : {p // PU s.sum p} => μ) :=
    hbm.comp (hR.prod (MeasurePreserving.id _))
  have hΞ : MeasurePreserving (MeasurableEquiv.prodAssoc.trans
        ((MeasurableEquiv.refl ({p // PW sb p} → K)).prodCongr
          (((MeasurableEquiv.piCongrLeft (fun _ => K) (revEquiv hsb)).prodCongr
            (MeasurableEquiv.refl ({p // PN sb p} → K))).trans b)))
      (((Measure.pi fun _ : {p // PW sb p} => μ).prod (Measure.pi fun _ : {p // PV sb p} => μ)).prod
        (Measure.pi fun _ : {p // PN sb p} => μ))
      ((Measure.pi fun _ : {p // PW sb p} => μ).prod (Measure.pi fun _ : {p // PU s.sum p} => μ)) :=
    ((MeasurePreserving.id _).prod hB2).comp (measurePreserving_prodAssoc _ _ _)
  have hΨ : MeasurePreserving (a.prodCongr (MeasurableEquiv.refl ({p // PN sb p} → K)))
      (((Measure.pi fun _ : {p // PW sb p} => μ).prod (Measure.pi fun _ : {p // PV sb p} => μ)).prod
        (Measure.pi fun _ : {p // PN sb p} => μ))
      ((Measure.pi fun _ : {p // PL s.sum p} => μ).prod (Measure.pi fun _ : {p // PN sb p} => μ)) :=
    ham.prod (MeasurePreserving.id _)
  have hsl : ∀ A X : Matrix (Fin s.sum) (Fin s.sum) K, IsLowUni A → IsLowUni X →
      sLow (A * X) = sLow A + sLow X := by
    intro A X hA hX
    unfold sLow
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [Matrix.mul_apply, Finset.sum_eq_add j ⟨j.val + 1, h⟩]
      · rw [hX.2 j, mul_one, hA.2 ⟨j.val + 1, h⟩, one_mul]
      · intro hh
        have := congrArg Fin.val hh
        simp at this
      · rintro k _ ⟨hk1, hk2⟩
        rcases lt_or_gt_of_ne hk1 with hlt | hgt
        · rw [hX.1 hlt, mul_zero]
        · have h1 : (j : ℕ) < k := hgt
          have h2 : (k : ℕ) ≠ j.val + 1 := fun e => hk2 (Fin.ext e)
          have h3 : (⟨j.val + 1, h⟩ : Fin s.sum) < k := Fin.lt_def.2 (show j.val + 1 < k.val by omega)
          rw [hA.1 h3, zero_mul]
      · simp
      · simp
    · simp
  have hsu : ∀ Y B : Matrix (Fin s.sum) (Fin s.sum) K, IsUpUni Y → IsUpUni B →
      sUp (Y * B) = sUp Y + sUp B := by
    intro Y B hY hB
    unfold sUp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [Matrix.mul_apply, Finset.sum_eq_add j ⟨j.val + 1, h⟩]
      · rw [hY.2 j, one_mul, hB.2 ⟨j.val + 1, h⟩, mul_one, add_comm]
      · intro hh
        have := congrArg Fin.val hh
        simp at this
      · rintro k _ ⟨hk1, hk2⟩
        rcases lt_or_gt_of_ne hk1 with hlt | hgt
        · rw [hY.1 hlt, zero_mul]
        · have h1 : (j : ℕ) < k := hgt
          have h2 : (k : ℕ) ≠ j.val + 1 := fun e => hk2 (Fin.ext e)
          have h3 : (⟨j.val + 1, h⟩ : Fin s.sum) < k := Fin.lt_def.2 (show j.val + 1 < k.val by omega)
          rw [hB.1 h3, mul_zero]
      · simp
      · simp
    · simp
  rw [← hΨ.integral_comp', ← hΞ.integral_comp']
  congr 1
  funext w
  obtain ⟨⟨x, v⟩, y⟩ := w
  show G (mk (PL s.sum) (a (x, v)) * pt s t * mk (PN sb) y)
      (sLow (mk (PL s.sum) (a (x, v))) + sUp (mk (PN sb) y)) =
    G (mk (PW sb) x * pt s t * mk (PU s.sum) (b (MeasurableEquiv.piCongrLeft (fun _ => K) (revEquiv hsb) v, y)))
      (sLow (mk (PW sb) x) + sUp (mk (PU s.sum) (b (MeasurableEquiv.piCongrLeft (fun _ => K) (revEquiv hsb) v, y))))
  rw [ha x v, hb _ y]
  have hc : mk (PV sb) v * pt s t =
      pt s t * mk (PUV sb) (MeasurableEquiv.piCongrLeft (fun _ => K) (revEquiv hsb) v) := by
    rw [← conj_mk hsb t v, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Formalism.DoubleCosetMeasures.P.Phase.pt_mul_ptI, Matrix.one_mul]
  have hlowV : IsLowUni (mk (PV sb) v) := isLowUni_mk (P := PV sb) (fun p hp => hp.1) v
  have hupU : IsUpUni (mk (PUV sb) (MeasurableEquiv.piCongrLeft (fun _ => K) (revEquiv hsb) v)) :=
    isUpUni_mk (P := PUV sb) (fun p hp => hp.1) _
  have hph : sLow (mk (PV sb) v) =
      sUp (mk (PUV sb) (MeasurableEquiv.piCongrLeft (fun _ => K) (revEquiv hsb) v)) := by
    rw [sLow_eq_sUp_conj t hlowV (by rw [conj_mk hsb t v]; exact hupU), conj_mk hsb t v]
  congr 1
  · rw [Matrix.mul_assoc (mk (PW sb) x) (mk (PV sb) v), hc]
    simp only [Matrix.mul_assoc]
  · rw [hsl _ _ (isLowUni_mk (P := PW sb) (fun p hp => hp.1) x) hlowV,
      hsu _ _ hupU (isUpUni_mk (P := PN sb) (fun p hp => hp.1) y), hph]
    ring
end Formalism.MainNotions.LocalOrbitGerms.Dec
