-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.G.blowOfBl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T17:46:49.581578+00:00
-- url     : https://prove2.me/submissions/b20e2636-1797-448e-b614-8f058d4f1453

import Definitions.hex_f5.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_BlowOfBl
import Definitions.hex_92.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_LineEx
import Definitions.hex_cd.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_BlowUpOff
import Definitions.hex_e2.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_ExistsUnit
import Definitions.hex_38.hex_3a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_CoordEx
import Definitions.hex_9e.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_DChartEx
import Definitions.hex_c6.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_DCoord
import Definitions.hex_20.hex_16.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_BlowUpChart2
import Definitions.hex_b9.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_ExChart
import Definitions.hex_e5.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_BlowOfBl
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_8c.hex_b6.Thm_GroundTheory_LocalField_IsUnramified_iSup
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_e5.hex_3a.Thm_GroundTheory_LocalField_WeilGroup_coe_inertiaEquiv_apply
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_91.hex_9d.Thm_GroundTheory_LocalField_WeilGroup_toGal_mk
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_ee.hex_2c.Thm_GroundTheory_PAdicHodge_Moves_inv
import Theorems.hex_8f.hex_b8.Thm_GroundTheory_PAdicHodge_NormTower_Fam_one_val
import Theorems.hex_93.hex_69.Thm_GroundTheory_PAdicHodge_NormTower_Fam_zero_val
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_a3.hex_86.Thm_UpperTheory_Gal_KunnethLefschetz_G_blChart
import Theorems.hex_51.hex_8c.Thm_UpperTheory_Gal_KunnethLefschetz_G_blOff
import Theorems.hex_b9.hex_b3.Thm_UpperTheory_Gal_KunnethLefschetz_G_coordEx
import Theorems.hex_32.hex_ce.Thm_UpperTheory_Gal_KunnethLefschetz_G_dChartEx
import Theorems.hex_cf.hex_8b.Thm_UpperTheory_Gal_KunnethLefschetz_G_dCoord
import Theorems.hex_be.hex_e6.Thm_UpperTheory_Gal_KunnethLefschetz_G_exChart
import Theorems.hex_f0.hex_c5.Thm_UpperTheory_Gal_KunnethLefschetz_G_exDiv
import Theorems.hex_de.hex_b6.Thm_UpperTheory_Gal_KunnethLefschetz_G_lineEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.WeilGroup.coe_inertiaEquiv_apply
attribute [local simp] GroundTheory.LocalField.WeilGroup.toGal_mk
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.one_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.zero_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_one
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_zero
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_eq_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_neg
attribute [local simp] GroundTheory.PAdicHodge.nrm_one
attribute [local simp] GroundTheory.PAdicHodge.nrm_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry UpperTheory.Gal.DifferentialFormSections ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Onto
namespace UpperTheory.Gal.KunnethLefschetz.G
private theorem etale_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (h : φ.Etale) (σ : Type) :
    (MvPolynomial.map φ : MvPolynomial σ A →+* MvPolynomial σ B).Etale := by
  algebraize [φ]
  let := MvPolynomial.algebraMvPolynomial (σ := σ) (R := A) (S := B)
  have hp : Algebra.IsPushout A (MvPolynomial σ A) B (MvPolynomial σ B) := inferInstance
  haveI := hp.symm
  exact RingHom.Etale.isStableUnderBaseChange A B (MvPolynomial σ A) (MvPolynomial σ B) h
private theorem etale_sum {R B C : Type} [CommRing R] [CommRing B] [CommRing C] (φ : R →+* B) (ψ : B →+* C)
    {n d : ℕ} (u : Fin n → B) (t : Fin d → C)
    (hu : (MvPolynomial.eval₂Hom φ u : MvPolynomial (Fin n) R →+* B).Etale)
    (ht : (MvPolynomial.eval₂Hom ψ t : MvPolynomial (Fin d) B →+* C).Etale) :
    (MvPolynomial.eval₂Hom (ψ.comp φ) (Sum.elim (fun k => ψ (u k)) t) :
      MvPolynomial (Fin n ⊕ Fin d) R →+* C).Etale := by
  let e : MvPolynomial (Fin n ⊕ Fin d) R ≃+* MvPolynomial (Fin d) (MvPolynomial (Fin n) R) :=
    ((MvPolynomial.renameEquiv R (Equiv.sumComm (Fin n) (Fin d))).trans
      (MvPolynomial.sumAlgEquiv R (Fin d) (Fin n))).toRingEquiv
  have he : (e : MvPolynomial (Fin n ⊕ Fin d) R →+* MvPolynomial (Fin d) (MvPolynomial (Fin n) R)).Etale :=
    RingHom.Etale.of_bijective (show Function.Bijective e from e.bijective)
  have key : (MvPolynomial.eval₂Hom (ψ.comp φ) (Sum.elim (fun k => ψ (u k)) t) :
      MvPolynomial (Fin n ⊕ Fin d) R →+* C) =
      (MvPolynomial.eval₂Hom ψ t).comp ((MvPolynomial.map (MvPolynomial.eval₂Hom φ u)).comp (e : _ →+* _)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [e]
    · rintro (i | j) <;> simp [e]
  rw [key]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.stableUnderComposition _ _ he (etale_map _ hu _)) ht
private theorem chart_etale {R : Type} [CommRing R] {Z : Sch R} {d : ℕ} (c : DChart Z d) :
    (MvPolynomial.eval₂Hom (Pb.strV (XX Z).hom c.N) (Sum.elim (fun k => secMap (p1 Z) c.h1 (c.u k)) c.s) :
      MvPolynomial (Fin d ⊕ Fin d) R →+* Γ((XX Z).left, c.N)).Etale := by
  have h := etale_sum (algebraMap R (Sec Z c.U)) (secMap (p1 Z) c.h1).toRingHom c.u c.s c.coord.2
    (dCoord R Z d c)
  have e : ((secMap (p1 Z) c.h1).toRingHom.comp (algebraMap R (Sec Z c.U))) = Pb.strV (XX Z).hom c.N := by
    ext r
    exact (secMap (p1 Z) c.h1).commutes r
  rw [e] at h
  exact h
private theorem ker_app {R : Type} [CommRing R] {X Y : Sch R} (i : Y ⟶ X) (V : X.left.Opens) :
    RingHom.ker (i.left.app V).hom = RingHom.ker (secMap i (le_refl (i.left ⁻¹ᵁ V))).toRingHom := by
  rw [Scheme.Hom.app_eq_appLE]
  rfl
end UpperTheory.Gal.KunnethLefschetz.G
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry UpperTheory.Gal.DifferentialFormSections ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
namespace UpperTheory.Gal.KunnethLefschetz.G
theorem _root_.solution : BlowOfBl := by
  intro R _ _ Z W d _ _ π hπ
  obtain ⟨-, hcl, hoff⟩ := blOff R π hπ
  obtain ⟨L, s, hdiv⟩ := exDiv R d π hπ
  have hloc : ∀ y : W.left, ∃ (V : W.left.Opens) (s : Γ(W.left, V)), y ∈ V ∧ IsAffineOpen V ∧
      s ∈ nonZeroDivisors Γ(W.left, V) ∧ RingHom.ker ((exI π).left.app V).hom = Ideal.span {s} := by
    intro y
    have hy : y ∈ iSup L.U := by rw [L.cov.cov]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
    exact ⟨L.U j, s j, hj, L.cov.aff j, hdiv.nzd j, (ker_app (exI π) (L.U j)).trans (hdiv.ker j)⟩
  obtain ⟨D, f, f_nat, f_u, f_unit, hsup, het, hσ⟩ := lineEx (exI π).left hloc
  have hex : ∀ z : Z.left, ∃ c : DChart Z d, (dg Z).left z ∈ c.N := by
    intro z
    obtain ⟨U, u, hz, hc⟩ := coordEx R Z d z
    obtain ⟨c, -, -, h⟩ := (dChartEx R Z d).1 U u hc z hz
    exact ⟨c, h⟩
  choose c hc using hex
  haveI : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace Z.hom
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun z => (((dg Z).left ⁻¹ᵁ (c z).N : Z.left.Opens) : Set Z.left))
    (fun z => ((dg Z).left ⁻¹ᵁ (c z).N).isOpen) (fun z _ => Set.mem_iUnion.2 ⟨z, hc z⟩)
  have hb : ∀ α : T, BChart π (c α).N (c α).s := fun α => (blChart R π hπ d (c α)).some
  have hσ' : ∀ (α : T) (k : Fin d), ∃ σ : ((hb α).V k : Scheme.{0}) ⟶ D.Y, σ ≫ D.f = ((hb α).V k).ι ∧
      f σ = ((hb α).V k).topIso.inv.hom (secMap π ((hb α).le k) ((c α).s k)) := by
    intro α k
    obtain ⟨-, -, hk, -⟩ := exChart R π d (c α) (hb α) k
    exact hσ ((hb α).V k) _ ((hb α).aff k) ((hb α).nzd k) ((ker_app (exI π) _).trans hk)
  choose σ σ_f f_σ using hσ'
  have hopen : IsOpen (Set.range (dg Z).left)ᶜ := by
    haveI : IsClosedImmersion (dg Z).left := by
      change IsClosedImmersion (pullback.diagonal Z.hom)
      infer_instance
    exact (IsClosedImmersion.isClosedEmbedding (dg Z).left).isClosed_range.isOpen_compl
  let U : (XX Z).left.Opens := ⟨_, hopen⟩
  have hU : (U : Set (XX Z).left) = (Set.range (dg Z).left)ᶜ := rfl
  obtain ⟨hiso, hpre⟩ := hoff U hU
  refine ⟨D, het, ⟨{
    closed := by
      change IsClosedImmersion (pullback.diagonal Z.hom)
      infer_instance
    f := fun a => f a
    f_nat := f_nat
    f_u := f_u
    U := U
    U_eq := hU
    iso := hiso
    unit := fun {V} a ha => f_unit a fun v hv => by
      have h1 : (a ≫ D.f) v ∈ ((π.left ⁻¹ᵁ U : W.left.Opens) : Set W.left) := by
        have h2 := ha (show v ∈ (⊤ : V.Opens) from trivial)
        simpa using h2
      rw [hpre] at h1
      exact h1 hv
    loc := hsup
    ι := T
    V := fun α => (c α).N
    cover := fun z _ => by
      obtain ⟨w, hw⟩ := Set.mem_iUnion.1 (hT (Set.mem_univ z))
      obtain ⟨hwT, hw⟩ := Set.mem_iUnion.1 hw
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨w, hwT⟩, hw⟩
    c := fun α =>
      { affine := (c α).aff
        n := d
        x := fun k => secMap (p1 Z) (c α).h1 ((c α).u k)
        t := (c α).s
        etale := chart_etale (c α)
        ker := (ker_app (dg Z) (c α).N).trans (c α).ker
        C := (hb α).V
        C_aff := (hb α).aff
        C_le := (hb α).le
        C_cover := (hb α).cov.ge
        u := (hb α).y
        surj := (hb α).surj
        rel := (hb α).ker
        inter := (hb α).inter }
    σ := σ
    σ_f := σ_f
    f_σ := f_σ }⟩⟩
end UpperTheory.Gal.KunnethLefschetz.G
