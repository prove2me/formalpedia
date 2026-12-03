-- Prove2me | solution 1 for GlobalTheory.InertSign.exists_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:31:31.637122+00:00
-- url     : https://prove2.me/submissions/39ca1c25-9c26-4d9a-91cd-afe70c792751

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
import Theorems.hex_9d.hex_54.Thm_GlobalTheory_InertSign_stable_of_inert
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_23.hex_e1.Thm_GlobalTheory_T_exists_local_component_unitary_matrix
import Theorems.hex_df.hex_54.Thm_GlobalTheory_T_exists_transvection_vectors_neighbour
import Theorems.hex_79.hex_05.Thm_GlobalTheory_T_unitaryTransvection_moves_lattice_at_prime
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
open GlobalTheory GlobalTheory.InertSign
namespace GlobalTheory.InertSign
theorem _root_.solution {D : D7} {n q : ℕ} (hq : q.Prime) (hi : InertQ D q) {P : Ideal (𝓞 D.host.E)} (hP : P.IsMaximal)
    (hqP : (q : 𝓞 D.host.E) ∈ P) {B : Lat D n} {x : Fin n → D.host.E} (hB : SD D B) (hx : NbD D P B x) :
    ∃ (g : GA D n) (w : Fin n → D.host.E), SuppInert D (g : GL (Fin n) (AE D)) ∧ NbD D P B w ∧
      (∀ h : GA D n, Moves D (h : GL (Fin n) (AE D)) B → Moves D ((g * h : GA D n) : GL (Fin n) (AE D)) (nbr D B x)) ∧
      (∀ h : GA D n, Moves D (h : GL (Fin n) (AE D)) (nbr D B w) →
        Moves D ((g * h : GA D n) : GL (Fin n) (AE D)) (nbr D B w)) ∧
      (SD D (nbr D B w) → SD D (nbr D B x) → Tri D P (nbr D B w) B (nbr D B x)) := by
  have hst := stable_of_inert hq hi hP hqP
  obtain ⟨b, x', lam, m, hb, hx', hp, hθ, hw, hM, hl, hm, h1, h2⟩ := GlobalTheory.T.exists_transvection_vectors_neighbour D n q hq P hP hqP hst B x hB hx
  have hA : nbr D B (b + x') = nbM D B x ⊔ Submodule.span (𝓞 D.host.E) {b + x'} := by rw [nbr, hM]
  obtain ⟨s, hs, hsA, hsB⟩ := GlobalTheory.T.unitaryTransvection_moves_lattice_at_prime D n q P hst (nbM D B x) b x' lam m hp
    (fun y hy => by rw [← hM] at hy; exact hy.2) hw.2.2 hl hm h1 h2
  rw [← hA] at hsA
  rw [← hb, ← hx'] at hsB
  obtain ⟨g, hg, hmv⟩ := GlobalTheory.T.exists_local_component_unitary_matrix D n q hq s hs
  have hqs : ∀ (v : Fin n → D.host.E) (L : Lat D n), (∀ p ∈ P, p • v ∈ nbM D B x) →
      L = nbM D B x ⊔ Submodule.span (𝓞 D.host.E) {v} → ∀ y ∈ L, ((q : D.host.E) ^ 1) • y ∈ nbM D B x := by
    intro v L hv hL y hy
    rw [hL] at hy
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨o, rfl⟩ := Submodule.mem_span_singleton.1 hc
    have e : ∀ u : Fin n → D.host.E, ((q : D.host.E) ^ 1) • u = (q : 𝓞 D.host.E) • u := by
      intro u; rw [pow_one, ← algebraMap_smul D.host.E (q : 𝓞 D.host.E) u, map_natCast]
    rw [e, smul_add, smul_comm]
    exact add_mem (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ (hv _ hqP))
  refine ⟨g, b + x', fun p hp hn => hg p hp (fun h => hn (h ▸ hi)), hw, fun h hh => hmv h B _ hh ⟨1, ?_, ?_⟩ hsB,
    fun h hh => hmv h _ _ hh ⟨0, by simp, by simp⟩ hsA, fun a c => ⟨a, hB, c, nbM D B x, b, x', hA, hb, hx', hp, hθ⟩⟩
  · intro y hy
    exact (le_sup_left : nbM D B x ≤ nbr D B x) (hqs b B (fun p h => (hp p h).1) hb y hy)
  · intro y hy
    exact (hqs x' _ (fun p h => (hp p h).2) hx' y hy).1
end GlobalTheory.InertSign
