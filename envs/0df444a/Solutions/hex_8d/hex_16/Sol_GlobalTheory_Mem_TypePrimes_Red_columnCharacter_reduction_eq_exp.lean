-- Prove2me | solution 1 for GlobalTheory.Mem.TypePrimes.Red.columnCharacter_reduction_eq_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:44:15.903687+00:00
-- url     : https://prove2.me/submissions/8c926296-0c1d-4050-808c-aa5ef13a55c1

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_ae.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGLocIdGChiTied
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_5a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnCharacterReductionEqExp
import Theorems.hex_51.hex_2e.Thm_GlobalTheory_Mem_TypePrimes_Red_mem_lowIdeal
import Theorems.hex_1a.hex_f7.Thm_GlobalTheory_Mem_TypePrimes_Red_lowIdeal_isPrime
import Theorems.hex_ee.hex_05.Thm_GlobalTheory_Mem_TypePrimes_Red_residue_eq_zero_of_val
import Theorems.hex_c2.hex_c9.Thm_GlobalTheory_Mem_TypePrimes_Red_exists_nat_sub_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_ColPeriod_mem_divs
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_ee.hex_93.Thm_GlobalTheory_Mem_Col2_xiDet_one
import Theorems.hex_81.hex_bf.Thm_GlobalTheory_Mem_TypePrimes_mem_vGs
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Mem.Col2.xiDet_one
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TypePrimes GlobalTheory.Mem.TypePrimes.Red
variable {X : Fields} {Pr : Primes X} {m : ℕ}
namespace GlobalTheory.Mem.TypePrimes.Red
theorem _root_.solution (Ch : Chars X Pr m) (hPr : Pr.Ok) (cm : CMData X.F X.E) (σ₀ : X.K →+* ℂ) (xi : X.E)
    (hW : Ch.WeilTied σ₀ xi) (t : 𝓞 X.E) (ht : xi * (t : X.E) = 1) (G : GLoc X.F X.E cm.sig Pr.g) (hpi : G.piG = Pr.piG)
    (hsig : ∀ x : 𝓞 X.E, cm.sig (x : X.E) = (X.conjO x : X.E))
    (hpsi : ∀ j v h (w : {w // w ∈ Pr.vGs}), w.1.under (𝓞 X.F) = v → ∀ n : ℕ,
      G.psi0 j v h (n : kv X.F v) = σ₀ (Ch.psi0 w (n : 𝓞 X.E ⧸ w.1.asIdeal)))
    (k : Fin 2) (v : HeightOneSpectrum (𝓞 X.F)) (h : ((Pr.g k : ℕ) : 𝓞 X.F) ∈ v.asIdeal)
    (hN : Ideal.absNorm v.asIdeal = Pr.g k) (c y : 𝓞 X.F)
    (hc : Valued.v (algebraMap X.F (v.adicCompletion X.F) (c : X.F) -
      G.phi k v h (inclE (F := X.F) (v.adicCompletion X.F) xi)) < 1)
    (z : v.adicCompletionIntegers X.F) (hz : (z : v.adicCompletion X.F) = algebraMap X.F (v.adicCompletion X.F) (y : X.F)) :
    ∃ b : ℕ, c * y - (b : 𝓞 X.F) ∈ v.asIdeal ∧ G.psi0 k v h (IsLocalRing.residue _ z) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℤ) / ((Pr.g k : ℕ) : ℂ)) := by
  classical
  have hgp := hPr.g_prime k
  let f : X.E →+* v.adicCompletion X.F := (G.phi k v h).comp (inclE (F := X.F) (v.adicCompletion X.F))
  have hf : ∀ a : X.F, f (algebraMap X.F X.E a) = algebraMap X.F (v.adicCompletion X.F) a := by
    intro a
    show (G.sp k v h ((algebraMap X.F X.E a) ⊗ₜ[X.F] (1 : v.adicCompletion X.F))).1 = _
    have e : (algebraMap X.F X.E a) ⊗ₜ[X.F] (1 : v.adicCompletion X.F) =
        (1 : X.E) ⊗ₜ[X.F] algebraMap X.F (v.adicCompletion X.F) a := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    rw [e, G.sp_alg]
  have hlow : ∀ a : 𝓞 X.F, algebraMap (𝓞 X.F) (𝓞 X.E) a ∈ lowIdeal v f ↔ a ∈ v.asIdeal := by
    intro a
    rw [mem_lowIdeal, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := X.F) v a]
    have e : f ((algebraMap (𝓞 X.F) (𝓞 X.E) a : 𝓞 X.E) : X.E) = algebraMap X.F (v.adicCompletion X.F) (a : X.F) := hf _
    rw [e, Examples₂.adicCompl_val_algebraMap]
  have hg0 : ((Pr.g k : ℕ) : 𝓞 X.E) ≠ 0 := Nat.cast_ne_zero.2 hgp.ne_zero
  have hpr := lowIdeal_isPrime v f
  let w : HeightOneSpectrum (𝓞 X.E) := ⟨lowIdeal v f, hpr, fun e => hg0 (by
    have h1 := (hlow _).2 h
    rw [e, map_natCast] at h1
    exact Ideal.mem_bot.1 h1)⟩
  have hunder : w.under (𝓞 X.F) = v := by
    apply HeightOneSpectrum.ext
    ext a
    exact hlow a
  have hcp : X.conjO (Pr.piG k) ≠ 0 := by
    intro e
    have h1 := hPr.piG_norm k
    rw [e, mul_zero] at h1
    exact hg0 h1.symm
  have hwG : w ∈ Pr.vG k := by
    refine (Formalism.L2.Col.mem_divs hcp _).2 ?_
    show Valued.v (f ((X.conjO (Pr.piG k) : 𝓞 X.E) : X.E)) < 1
    rw [← hsig, ← hpi]
    exact G.sp_pi k v h
  have hwN : Ideal.absNorm w.asIdeal = Pr.g k := hPr.vG_norm k w hwG
  let w' : {w // w ∈ Pr.vGs} := ⟨w, mem_vGs hwG⟩
  have hcard : Nat.card (𝓞 X.F ⧸ v.asIdeal) = Pr.g k := by
    rw [← hN, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  obtain ⟨n, hn⟩ := exists_nat_sub_mem v.asIdeal hgp hcard y
  obtain ⟨b, hb⟩ := exists_nat_sub_mem v.asIdeal hgp hcard (c * y)
  refine ⟨b, hb, ?_⟩

  have hres : IsLocalRing.residue (v.adicCompletionIntegers X.F) z = (n : kv X.F v) := by
    have h1 : IsLocalRing.residue (v.adicCompletionIntegers X.F) (z - (n : v.adicCompletionIntegers X.F)) = 0 := by
      apply residue_eq_zero_of_val
      have e : ((z - (n : v.adicCompletionIntegers X.F) : v.adicCompletionIntegers X.F) : v.adicCompletion X.F) =
          algebraMap X.F (v.adicCompletion X.F) (((y - (n : 𝓞 X.F) : 𝓞 X.F)) : X.F) := by
        push_cast
        rw [hz]
      rw [e, Examples₂.adicCompl_val_algebraMap]
      exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := X.F) v _).2 hn
    rw [map_sub, sub_eq_zero, map_natCast] at h1
    exact h1
  rw [hres, hpsi k v h w' hunder n]
  have hfx : f xi * f (t : X.E) = 1 := by rw [← map_mul, ht, map_one]
  have hc' : Valued.v (f (algebraMap X.F X.E (c : X.F)) - f xi) < 1 := by
    rw [hf]; exact hc
  have hcv : Valued.v (f (algebraMap X.F X.E (c : X.F))) ≤ 1 := val_le_one v f (algebraMap (𝓞 X.F) (𝓞 X.E) c)
  have hxv : Valued.v (f xi) ≤ 1 := by
    have e : f xi = f (algebraMap X.F X.E (c : X.F)) - (f (algebraMap X.F X.E (c : X.F)) - f xi) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le hcv hc'.le)
  have htw : t ∉ w.asIdeal := by
    intro hm
    have h1 : Valued.v (f (t : X.E)) < 1 := hm
    have h2 := congrArg Valued.v hfx
    rw [map_mul, map_one] at h2
    exact absurd h2 (ne_of_lt (lt_of_le_of_lt (by simpa using mul_le_mul' hxv (le_refl _)) h1))
  have hred : redP w xi = Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 X.F) (𝓞 X.E) c) := by
    refine redP_eq w (r := 1) (s := t) htw (by rw [map_one, mul_comm]; exact ht) ?_
    rw [← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    show Valued.v (f ((t * algebraMap (𝓞 X.F) (𝓞 X.E) c - 1 : 𝓞 X.E) : X.E)) < 1
    have e : f ((t * algebraMap (𝓞 X.F) (𝓞 X.E) c - 1 : 𝓞 X.E) : X.E) =
        f (t : X.E) * (f (algebraMap X.F X.E (c : X.F)) - f xi) := by
      have e1 : ((t * algebraMap (𝓞 X.F) (𝓞 X.E) c - 1 : 𝓞 X.E) : X.E) = (t : X.E) * algebraMap X.F X.E (c : X.F) - 1 := by
        push_cast
        rfl
      rw [e1, map_sub, map_mul, map_one, mul_sub, mul_comm (f (t : X.E)) (f xi), hfx]
    rw [e, map_mul]
    exact lt_of_le_of_lt (by simpa using mul_le_mul' (val_le_one v f t) (le_refl _)) hc'
  have hcong : redP w xi * ((n : ℕ) : 𝓞 X.E ⧸ w.asIdeal) = (((b : ℤ)) : 𝓞 X.E ⧸ w.asIdeal) := by
    rw [hred]
    have h1 : c * (n : 𝓞 X.F) - (b : 𝓞 X.F) ∈ v.asIdeal := by
      have e : c * (n : 𝓞 X.F) - (b : 𝓞 X.F) = (c * y - (b : 𝓞 X.F)) - c * (y - (n : 𝓞 X.F)) := by ring
      rw [e]
      exact sub_mem hb (Ideal.mul_mem_left _ _ hn)
    have h2 := (hlow _).2 h1
    have h3 := (Ideal.Quotient.eq_zero_iff_mem (I := lowIdeal v f)).2 h2
    rw [map_sub, map_sub, map_mul, map_mul, map_natCast, map_natCast, map_natCast, map_natCast, sub_eq_zero] at h3
    simpa using h3
  have hfin := hW w' (n : 𝓞 X.E ⧸ w.asIdeal) (b : ℤ) hcong
  have hq : (qOf w'.1 : ℂ) = ((Pr.g k : ℕ) : ℂ) := by
    show ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) = _
    rw [hwN]
  rw [hq] at hfin
  exact hfin
end GlobalTheory.Mem.TypePrimes.Red
