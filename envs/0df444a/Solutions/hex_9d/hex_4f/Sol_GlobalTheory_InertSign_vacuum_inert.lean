-- Prove2me | solution 1 for GlobalTheory.InertSign.vacuum_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:07:38.481358+00:00
-- url     : https://prove2.me/submissions/39d4f884-9696-4c0c-acec-f136f401b849

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_e9.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeToStatement
import Definitions.hex_6c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleConstantEqOneDistributiveStatement
import Definitions.hex_74.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleConstantEqNegOnePowStatement
import Definitions.hex_1c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLatticesFormSelfDualTriplesStatement
import Definitions.hex_f5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeTriplesDistributiveStatement
import Definitions.hex_8e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleDataOfNeighbourTripleStatement
import Definitions.hex_24.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleDiagonalDataOfSelfDualNeighbourTripleStatement
import Definitions.hex_4a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTransvectionVectorsNeighbourStatement
import Definitions.hex_fc.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTransvectionMovesLatticeAtPrimeStatement
import Definitions.hex_24.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalComponentUnitaryMatrixStatement
import Definitions.hex_5e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TrivialAtPrimeAdelicGLSubgroupStatement
import Definitions.hex_0f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardParitySignLengthOfEqStatement
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaFunctionsAllLevelsClosureStatement
import Definitions.hex_e4.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationThetaMovedLatticeStatement
import Definitions.hex_f4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationCommHeisenbergIntertwinerStatement
import Definitions.hex_2f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationVacuumSignInertPlaces
import Theorems.hex_c0.hex_83.Thm_GlobalTheory_InertSign_Iop_smul
import Theorems.hex_7f.hex_da.Thm_GlobalTheory_InertSign_sd_of_moves
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_InertSign_moves_one
import Theorems.hex_7b.hex_88.Thm_GlobalTheory_InertSign_intG_of_moves
import Theorems.hex_49.hex_a0.Thm_GlobalTheory_InertSign_suppInert_one
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_InertSign_core
import Theorems.hex_2d.hex_ab.Thm_GlobalTheory_InertSign_delta_ne_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_NbVec_IntE_mul
import Theorems.hex_bc.hex_3a.Thm_GlobalTheory_T_kernelLattices_form_selfDual_triples
import Theorems.hex_a6.hex_0a.Thm_GlobalTheory_T_thetaFunctions_all_levels_closure
import Theorems.hex_73.hex_9d.Thm_GlobalTheory_T_thetaLattice_triples_distributive
import Theorems.hex_e2.hex_6e.Thm_GlobalTheory_T_thetaTripleConstant_eq_neg_one_pow
import Theorems.hex_f8.hex_93.Thm_GlobalTheory_T_thetaTripleConstant_eq_one_distributive
import Theorems.hex_b2.hex_ca.Thm_GlobalTheory_T_thetaTripleData_of_neighbourTriple
import Theorems.hex_a9.hex_6c.Thm_GlobalTheory_T_thetaTripleDiagonalData_of_selfDualNeighbourTriple
import Theorems.hex_e8.hex_c7.Thm_GlobalTheory_T_weilRepresentation_comm_heisenbergIntertwiner
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_T_weilRepresentation_theta_moved_lattice
import Theorems.hex_b8.hex_94.Thm_GlobalTheory_ThetaLine_theta_line
import Theorems.hex_63.hex_25.Thm_GlobalTheory_WeilInter_sd_of_moves
import Theorems.hex_91.hex_21.Thm_GlobalTheory_WeilTheta_sd_of_moves
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_89.hex_5c.Thm_GlobalTheory_theta_translation_intertwiner_unitary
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
noncomputable section
open GlobalTheory.InertSign
namespace GlobalTheory.InertSign
theorem _root_.solution : ∀ D : D7, odd3 D := by
  intro D cc δ hc N N' _ e0 he0 W g g' L₁ L₁' sg sg' mg mg'
  have hδ := delta_ne_zero hc
  have hK : ∀ {L : Lat D N} {L' : Lat D N'}, SD D L → SD D L' → KLat D (tor0 D cc δ) (La D (tor0 D cc δ) L L') :=
    fun h h' => Or.inr ⟨_, _, h, h', rfl⟩
  obtain ⟨-, -, hII, htp⟩ := GlobalTheory.T.kernelLattices_form_selfDual_triples D cc δ hc N N'
  obtain ⟨hTT, -⟩ := GlobalTheory.T.thetaFunctions_all_levels_closure D cc δ hc N N'
  obtain ⟨d1, d2, d3⟩ := GlobalTheory.T.thetaLattice_triples_distributive D cc δ N N'
  have huni := GlobalTheory.theta_translation_intertwiner_unitary D cc δ hc N N'
  have hline := GlobalTheory.ThetaLine.theta_line D (GlobalTheory.InducedType.induced_type D).1 cc δ hc N N'
  have s0 : SD D (stdL D N) := sd_of_moves (moves_one D N)
  have s0' : SD D (stdL D N') := sd_of_moves (moves_one D N')
  have m1 : Moves D ((1 * 1 : GA D N) : GL (Fin N) (AE D)) (stdL D N) := by rw [one_mul]; exact moves_one D N
  have m1' : Moves D ((1 * 1 : GA D N') : GL (Fin N') (AE D)) (stdL D N') := by rw [one_mul]; exact moves_one D N'
  have i1 : IntG D ((1 : GA D N) : GL (Fin N) (AE D)) := by
    have := intG_of_moves (moves_one D N) (moves_one D N)
    rwa [inv_one, one_mul] at this
  have i1' : IntG D ((1 : GA D N') : GL (Fin N') (AE D)) := by
    have := intG_of_moves (moves_one D N') (moves_one D N')
    rwa [inv_one, one_mul] at this
  have he0T := hTT _ _ s0 s0' e0 he0
  have hdist : ∀ A₁ A₂ A₃, KLat D (tor0 D cc δ) A₁ → KLat D (tor0 D cc δ) A₂ → KLat D (tor0 D cc δ) A₃ → Dist A₁ A₂ A₃ →
      ∀ e ∈ ThSp D (tor0 D cc δ) (N := N) (N' := N') A₁, e ≠ 0 →
      Iop D (tor0 D cc δ) A₂ A₃ (Iop D (tor0 D cc δ) A₁ A₂ e) = Iop D (tor0 D cc δ) A₁ A₃ e := by
    intro A₁ A₂ A₃ k₁ k₂ k₃ hd e he hne
    obtain ⟨μ, hμ⟩ := htp A₁ A₂ A₃ k₁ k₂ k₃ e he hne
    have h1 := GlobalTheory.T.thetaTripleConstant_eq_one_distributive D _ N N' _ _ _ e μ hμ hd
    rw [hμ.2.2.2.2.2.2.2.2.2, h1]
    funext z; rw [one_mul]
  have htr : ∀ A₁ A₂ A₃, KLat D (tor0 D cc δ) A₁ → KLat D (tor0 D cc δ) A₂ → KLat D (tor0 D cc δ) A₃ →
      ∀ (P : Ideal (𝓞 D.host.E)) (r : ℕ), P.IsMaximal → (∀ a ∈ P, sgO D a ∈ P) → (∃ a, a - sgO D a ∉ P) →
      TriDat D (tor0 D cc δ) A₁ A₂ A₃ P r → ∀ e ∈ ThSp D (tor0 D cc δ) (N := N) (N' := N') A₁, e ≠ 0 →
      Iop D (tor0 D cc δ) A₂ A₃ (Iop D (tor0 D cc δ) A₁ A₂ e) = ((-1 : ℂ) ^ r) • Iop D (tor0 D cc δ) A₁ A₃ e := by
    intro A₁ A₂ A₃ k₁ k₂ k₃ P r hP hst ha hd e he hne
    obtain ⟨μ, hμ⟩ := htp A₁ A₂ A₃ k₁ k₂ k₃ e he hne
    have h1 := GlobalTheory.T.thetaTripleConstant_eq_neg_one_pow D _ N N' _ _ _ e μ hμ P r hP hst ha hd
    rw [hμ.2.2.2.2.2.2.2.2.2, h1]
    rfl
  have hsq : ∀ r : ℕ, (-1 : ℂ) ^ r * (-1) ^ r = 1 := fun r => by rw [← mul_pow]; simp
  have c1 := core (T := tor0 D cc δ) (fun L => La D (tor0 D cc δ) L (stdL D N')) (fun h => W.Om h 1) e0 ((-1) ^ N') (hsq _) W.nz he0
    (fun _ _ a b e he => ⟨(huni _ _ (hK a s0') (hK b s0') e he).2.1, (huni _ _ (hK a s0') (hK b s0') e he).2.2.2⟩)
    (fun _ a => hII _ (hK a s0')) (fun _ a => (hline _ (hK a s0')).1)
    (fun a b => by rw [← W.mul a b 1 1 e0 he0T, one_mul])
    (fun a L hL F hF c => W.smul a 1 c F (hTT _ _ hL s0' F hF))
    (fun k a b => W.inert k 1 a i1' b (suppInert_one D N'))
    (fun h L a => GlobalTheory.T.weilRepresentation_theta_moved_lattice D cc δ hc N N' e0 W h 1 1 1 _ _ _ _ (moves_one D N) (moves_one D N') (by rwa [mul_one]) m1' e0 he0)
    (fun a h k _ _ _ _ b c d e F hF => GlobalTheory.T.weilRepresentation_comm_heisenbergIntertwiner D cc δ hc hδ N N' e0 W a h k 1 1 1 _ _ _ _ _ _ _ _ b (moves_one D N') c m1' d
      (moves_one D N') e m1' F hF)
    (fun _ _ _ a b c d => hdist _ _ _ (hK a s0') (hK b s0') (hK c s0') (d2 _ _ _ _ a c d))
    (fun P A B C a b c d => htr _ _ _ (hK d.1 s0') (hK d.2.1 s0') (hK d.2.2.1 s0') P N' a b c
      (GlobalTheory.T.thetaTripleDiagonalData_of_selfDualNeighbourTriple D cc δ hc.1.1 hδ N N' P a b A B C d)) g L₁ sg mg
  have c2 := core (T := tor0 D cc δ) (fun L => La D (tor0 D cc δ) (stdL D N) L) (fun h => W.Om 1 h) e0 ((-1) ^ N) (hsq _) W.nz he0
    (fun _ _ a b e he => ⟨(huni _ _ (hK s0 a) (hK s0 b) e he).2.1, (huni _ _ (hK s0 a) (hK s0 b) e he).2.2.2⟩)
    (fun _ a => hII _ (hK s0 a)) (fun _ a => (hline _ (hK s0 a)).1)
    (fun a b => by rw [← W.mul 1 1 a b e0 he0T, one_mul])
    (fun a L hL F hF c => W.smul 1 a c F (hTT _ _ s0 hL F hF))
    (fun k a b => W.inert 1 k i1 a (suppInert_one D N) b)
    (fun h L a => GlobalTheory.T.weilRepresentation_theta_moved_lattice D cc δ hc N N' e0 W 1 1 h 1 _ _ _ _ (moves_one D N) (moves_one D N') m1 (by rwa [mul_one]) e0 he0)
    (fun a h k _ _ _ _ b c d e F hF => GlobalTheory.T.weilRepresentation_comm_heisenbergIntertwiner D cc δ hc hδ N N' e0 W 1 1 1 a h k _ _ _ _ _ _ _ _ (moves_one D N) b m1 c
      (moves_one D N) d m1 e F hF)
    (fun _ _ _ a b c d => hdist _ _ _ (hK s0 a) (hK s0 b) (hK s0 c) (d1 _ _ _ _ a c d))
    (fun P A B C a b c d => htr _ _ _ (hK s0 d.1) (hK s0 d.2.1) (hK s0 d.2.2.1) P N a b c
      (GlobalTheory.T.thetaTripleData_of_neighbourTriple D cc δ hc.1.1 hδ N N' P a A B C d)) g' L₁' sg' mg'
  have sL := sd_of_moves mg
  have sL' := sd_of_moves mg'
  have h1 : W.Om g g' e0 = W.Om 1 g' (W.Om g 1 e0) := by rw [← W.mul 1 g g' 1 e0 he0T, one_mul, mul_one]
  have hI1 := (huni _ _ (hK s0 s0') (hK sL s0') e0 he0).2.1
  have h2 := GlobalTheory.T.weilRepresentation_comm_heisenbergIntertwiner D cc δ hc hδ N N' e0 W 1 1 g g' 1 1 _ _ _ _ _ _ _ _ (moves_one D N) (moves_one D N') m1
    (by rw [mul_one]; exact mg') mg (moves_one D N') (by rw [one_mul]; exact mg) (by rw [mul_one]; exact mg') e0 he0
  rw [h1, c1, W.smul 1 g' _ _ (hTT _ _ sL s0' _ hI1), h2, c2, Iop_smul,
    hdist _ _ _ (hK s0 s0') (hK s0 sL') (hK sL sL') (d3 _ _ _ _ s0' sL') e0 he0 W.nz]
  funext z
  simp only [Pi.smul_apply, smul_eq_mul, La0, pow_add, pow_mul]
  ring
end GlobalTheory.InertSign
