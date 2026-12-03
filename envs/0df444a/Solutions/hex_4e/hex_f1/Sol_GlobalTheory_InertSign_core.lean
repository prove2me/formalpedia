-- Prove2me | solution 1 for GlobalTheory.InertSign.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:50:32.866866+00:00
-- url     : https://prove2.me/submissions/79c4718b-c606-49cd-a331-bc68728a3330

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
import Theorems.hex_a0.hex_71.Thm_GlobalTheory_InertSign_eqAt_of_moves
import Theorems.hex_49.hex_a0.Thm_GlobalTheory_InertSign_suppInert_one
import Theorems.hex_77.hex_8f.Thm_GlobalTheory_InertSign_suppInert_mul
import Theorems.hex_75.hex_b7.Thm_GlobalTheory_InertSign_suppInert_inv
import Theorems.hex_9d.hex_54.Thm_GlobalTheory_InertSign_stable_of_inert
import Theorems.hex_5a.hex_bf.Thm_GlobalTheory_InertSign_exists_move
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_1e.hex_a0.Thm_GlobalTheory_InertSign_sd_iff
import Theorems.hex_ff.hex_5f.Thm_GlobalTheory_T_exists_traceOne_integer_conj_diff_prime_to
import Theorems.hex_c5.hex_31.Thm_GlobalTheory_T_self_dual_lattices_neighbour_chain
import Theorems.hex_63.hex_25.Thm_GlobalTheory_WeilInter_sd_of_moves
import Theorems.hex_91.hex_21.Thm_GlobalTheory_WeilTheta_sd_of_moves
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
variable {D : D7} {T : Tor D} {N N' n : ℕ} (Λ : Lat D n → AddSubgroup (VC D N N'))
  (ω : GA D n → (VC D N N' → ℂ) → (VC D N N' → ℂ)) (e0 : VC D N N' → ℂ) (σ : ℂ)
namespace GlobalTheory.InertSign
theorem _root_.solution (hσ : σ * σ = 1) (hnz : e0 ≠ 0) (he0 : e0 ∈ ThSp D T (Λ (stdL D n)))
    (hI : ∀ L₁ L₂, SD D L₁ → SD D L₂ → ∀ e ∈ ThSp D T (Λ L₁), Iop D T (Λ L₁) (Λ L₂) e ∈ ThSp D T (Λ L₂) ∧
      Iop D T (Λ L₂) (Λ L₁) (Iop D T (Λ L₁) (Λ L₂) e) = e)
    (hII : ∀ L, SD D L → ∀ e ∈ ThSp D T (Λ L), Iop D T (Λ L) (Λ L) e = e)
    (hline : ∀ L, SD D L → ∀ F ∈ ThSp D T (Λ L), ∀ G ∈ ThSp D T (Λ L), G ≠ 0 → ∃ c : ℂ, F = c • G)
    (hmul : ∀ g h, ω (g * h) e0 = ω g (ω h e0))
    (hsm : ∀ g L, SD D L → ∀ F ∈ ThSp D T (Λ L), ∀ a : ℂ, ω g (a • F) = a • ω g F)
    (hin : ∀ k : GA D n, IntG D (k : GL (Fin n) (AE D)) → SuppInert D (k : GL (Fin n) (AE D)) → ω k e0 = e0)
    (hth : ∀ (h : GA D n) L, Moves D (h : GL (Fin n) (AE D)) L → ω h e0 ∈ ThSp D T (Λ L))
    (heq : ∀ (g h k : GA D n) L₁ L₂ M₁ M₂, Moves D (h : GL (Fin n) (AE D)) L₁ →
      Moves D ((g * h : GA D n) : GL (Fin n) (AE D)) L₂ → Moves D (k : GL (Fin n) (AE D)) M₁ →
      Moves D ((g * k : GA D n) : GL (Fin n) (AE D)) M₂ → ∀ F ∈ ThSp D T (Λ L₁),
        ω g (Iop D T (Λ L₁) (Λ M₁) F) = Iop D T (Λ L₂) (Λ M₂) (ω g F))
    (hbet : ∀ L₁ L₂ L₃, SD D L₁ → SD D L₂ → SD D L₃ → Bet D L₁ L₂ L₃ → ∀ e ∈ ThSp D T (Λ L₁), e ≠ 0 →
      Iop D T (Λ L₂) (Λ L₃) (Iop D T (Λ L₁) (Λ L₂) e) = Iop D T (Λ L₁) (Λ L₃) e)
    (htri : ∀ (P : Ideal (𝓞 D.host.E)) A B C, P.IsMaximal → (∀ a ∈ P, sgO D a ∈ P) → (∃ a, a - sgO D a ∉ P) →
      Tri D P A B C → ∀ e ∈ ThSp D T (Λ A), e ≠ 0 →
      Iop D T (Λ B) (Λ C) (Iop D T (Λ A) (Λ B) e) = σ • Iop D T (Λ A) (Λ C) e) :
    ∀ (h : GA D n) L, SuppInert D (h : GL (Fin n) (AE D)) → Moves D (h : GL (Fin n) (AE D)) L →
      ω h e0 = σ ^ lenQ D (stdL D n) L • Iop D T (Λ (stdL D n)) (Λ L) e0 := by
  have hsd0 : SD D (stdL D n) := sd_of_moves (moves_one D n)
  have hwd : ∀ (h₁ h₂ : GA D n) L, SuppInert D (h₁ : GL (Fin n) (AE D)) → SuppInert D (h₂ : GL (Fin n) (AE D)) →
      Moves D (h₁ : GL (Fin n) (AE D)) L → Moves D (h₂ : GL (Fin n) (AE D)) L → ω h₂ e0 = ω h₁ e0 := by
    intro h₁ h₂ L s₁ s₂ m₁ m₂
    have := hmul h₁ (h₁⁻¹ * h₂)
    rwa [mul_inv_cancel_left, hin _ (intG_of_moves m₁ m₂) (suppInert_mul (suppInert_inv s₁) s₂)] at this
  have hone : ω 1 e0 = e0 := by
    have := intG_of_moves (moves_one D n) (moves_one D n)
    rw [inv_one, one_mul] at this
    exact hin 1 this (suppInert_one D n)
  have hne : ∀ h, ω h e0 ≠ 0 := by
    intro h h0
    have h1 := hmul h⁻¹ h
    have h2 := hsm h⁻¹ _ hsd0 e0 he0 0
    rw [zero_smul, zero_smul] at h2
    rw [inv_mul_cancel, hone, h0, h2] at h1
    exact hnz h1
  have hstep : ∀ (q : ℕ) (P : Ideal (𝓞 D.host.E)) (B : Lat D n) (x : Fin n → D.host.E) (h : GA D n), q.Prime → InertQ D q →
      P.IsMaximal → (q : 𝓞 D.host.E) ∈ P → NbD D P B x → SuppInert D (h : GL (Fin n) (AE D)) →
      Moves D (h : GL (Fin n) (AE D)) B → ∃ k : GA D n, SuppInert D (k : GL (Fin n) (AE D)) ∧
        Moves D (k : GL (Fin n) (AE D)) (nbr D B x) ∧ ω h e0 = σ • Iop D T (Λ (nbr D B x)) (Λ B) (ω k e0) := by
    intro q P B x h hq hi hP hqP hx sh mh
    have hB := sd_of_moves mh
    obtain ⟨g, w, sg, hw, mC, mA, htr⟩ := exists_move hq hi hP hqP hB hx
    obtain ⟨g₂, -, sg₂, -, mA₂, -⟩ := exists_move hq hi hP hqP hB hw
    have mhA := mA₂ h mh
    have shA := suppInert_mul sg₂ sh
    set hA := g₂ * h
    have hAsd := sd_of_moves mhA
    have hCsd := sd_of_moves (mC h mh)
    obtain ⟨w0, -, hw0⟩ := GlobalTheory.T.exists_traceOne_integer_conj_diff_prime_to D q hq
    have eA := hth hA _ mhA
    have hIA := hI _ _ hAsd hB _ eA
    have hIne : Iop D T (Λ (nbr D B w)) (Λ B) (ω hA e0) ≠ 0 := by
      intro h0
      have h2 := hIA.2
      have h3 := Iop_smul D T (Λ B) (Λ (nbr D B w)) 0 0
      rw [zero_smul, zero_smul] at h3
      rw [h0, h3] at h2
      exact hne hA h2.symm
    obtain ⟨c, hc⟩ := hline B hB _ (hth h B mh) _ hIA.1 hIne
    have hfix : ω g (ω hA e0) = ω hA e0 := by
      rw [← hmul]; exact hwd _ _ _ shA (suppInert_mul sg shA) mhA (mA hA mhA)
    have hC : ω (g * h) e0 = c • Iop D T (Λ (nbr D B w)) (Λ (nbr D B x)) (ω hA e0) := by
      rw [hmul, hc, hsm g B hB _ hIA.1, heq g hA h _ _ _ _ mhA (mA hA mhA) mh (mC h mh) _ eA, hfix]
    have hT := htri P _ _ _ hP (stable_of_inert hq hi hP hqP) ⟨w0, hw0 P hP.isPrime hqP⟩ (htr hAsd hCsd) _ eA (hne hA)
    have hBC : Iop D T (Λ B) (Λ (nbr D B x)) (ω h e0) = σ • ω (g * h) e0 := by
      rw [hC, hc, Iop_smul, hT, smul_comm]
    refine ⟨g * h, suppInert_mul sg sh, mC h mh, ?_⟩
    rw [← Iop_smul, ← hBC, (hI _ _ hB hCsd _ (hth h B mh)).2]
  intro h L
  induction hl : lenQ D (stdL D n) L generalizing h L with
  | zero =>
    intro sh mh
    by_cases hL : stdL D n = L
    · subst hL
      rw [pow_zero, one_smul, hII _ hsd0 _ he0, hwd 1 h _ (suppInert_one D n) sh (moves_one D n) mh, hone]
    · obtain ⟨P, q, x, -, -, -, -, -, hlen⟩ := GlobalTheory.T.self_dual_lattices_neighbour_chain D n _ L hsd0 (sd_of_moves mh) hL
      omega
  | succ k ih =>
    intro sh mh
    have hL : stdL D n ≠ L := by
      intro hL
      rw [← hL, lenQ, Submodule.comap_subtype_self, Module.length_eq_zero] at hl
      simp at hl
    obtain ⟨P, q, x, hP, hq, hqP, hx0, hx, hlen⟩ := GlobalTheory.T.self_dual_lattices_neighbour_chain D n _ L hsd0 (sd_of_moves mh) hL
    have hi : InertQ D q := by
      by_contra hi
      obtain ⟨s, hs, h1, -⟩ := eqAt_of_moves hq mh (sh q hq hi)
      have h2 := h1 x hx0
      have h3 := hx.2.1 _ hqP
      obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hs
      apply hx.1
      have e1 : (s : D.host.E) • x = (s : 𝓞 D.host.E) • x := by
        rw [← algebraMap_smul D.host.E (s : 𝓞 D.host.E) x, map_natCast]
      rw [e1] at h2
      have e2 : x = (u : 𝓞 D.host.E) • (s : 𝓞 D.host.E) • x + (v : 𝓞 D.host.E) • (q : 𝓞 D.host.E) • x := by
        rw [smul_smul, smul_smul, ← add_smul]
        have := congrArg (Int.cast : ℤ → 𝓞 D.host.E) huv
        push_cast at this
        rw [this, one_smul]
      rw [e2]
      exact add_mem (L.smul_mem _ h2) (L.smul_mem _ h3)
    obtain ⟨g, sg, mg, hg⟩ := hstep q P L x h hq hi hP hqP hx sh mh
    have hbt : Bet D (stdL D n) (nbr D L x) L := by
      refine ⟨sup_le ?_ ?_, fun y hy => (le_sup_left : nbM D L x ≤ nbr D L x) ⟨hy.2, ?_⟩⟩
      · exact le_sup_of_le_right (le_inf le_sup_left fun y hy => hy.1)
      · exact le_sup_of_le_left (le_inf ((Submodule.span_singleton_le_iff_mem _ _).2 hx0) le_sup_right)
      · exact (((sd_iff D _).1 hsd0).2.2 y).1 hy.1 x hx0
    rw [hg, ih g _ (by omega) sg mg, Iop_smul, hbet _ _ _ hsd0 (sd_of_moves mg) (sd_of_moves mh) hbt _ he0 hnz,
      smul_smul, pow_succ']
end GlobalTheory.InertSign
