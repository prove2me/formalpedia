-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.subOps_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:49:08.793534+00:00
-- url     : https://prove2.me/submissions/22196291-6740-47ab-977c-f5dc78431ec2

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_8d.hex_53.Thm_Formalism_MainNotions_G_CountingStatementReduction_weight_condition_from_integral_form
import Theorems.hex_4c.hex_6a.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_rep
import Theorems.hex_b1.hex_16.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_wt
import Theorems.hex_29.hex_fb.Thm_Formalism_MainNotions_G_CountingStatementReduction_uzgens_sub
import Theorems.hex_49.hex_ea.Thm_Formalism_MainNotions_G_CountingStatementReduction_isoProj_of_set
import Theorems.hex_69.hex_69.Thm_Formalism_MainNotions_G_CountingStatementReduction_setProj_eq_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_25.hex_07.Thm_Formalism_GM_QuotientRingDecomposition_E_apply
import Theorems.hex_af.hex_d3.Thm_Formalism_GM_QuotientRingDecomposition_divQ_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fa.hex_4e.Thm_Formalism_MainNotions_G_GLWeightTheory_complete_reducibility_of_semisimple
import Theorems.hex_ee.hex_a9.Thm_Formalism_MainNotions_G_GLWeightTheory_gl_operator_preserves_multidegree
import Theorems.hex_34.hex_f8.Thm_Formalism_MainNotions_G_GLWeightTheory_highest_weight_dominant_holds
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_ce.hex_83.Thm_Formalism_MainNotions_G_GLWeightTheory_homogeneous_multidegree_findim
import Theorems.hex_e3.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_integral_formula_lattice_holds
import Theorems.hex_47.hex_ce.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_projector_theorem_field
import Theorems.hex_8d.hex_21.Thm_Formalism_MainNotions_G_GLWeightTheory_polynomial_weight_difference_le
import Theorems.hex_47.hex_db.Thm_Formalism_MainNotions_G_GLWeightTheory_prime_pow_smul_cast
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_e5.hex_b7.Thm_Formalism_MainNotions_G_GLWeightTheory_subrep_restriction_of_reducibility
import Theorems.hex_73.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_condition_from_integral_form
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GM.QuotientRingDecomposition.E_apply
attribute [local simp] Formalism.GM.QuotientRingDecomposition.divQ_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees MvPolynomial Finset
open Classical
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (D : Formalism.BasicNotions.D7) (p n' : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (S0 : UniformizedDVR p O) (hG : AdmissibleDVR p n' O) (N r n : ℕ) (hn : 0 < n) (Lt : Letters (Fin N)) (S : Set (Fin N))
    (φ : Fin n → Fin r) (hφ : Function.Injective φ)
    (hEx : ∀ lam : Fin n → ℤ, ∃ e, IsIsoProjSet (subOps (KK O) Lt S φ) {lam} e)
    (d : Fin N → ℕ) (T : Set (Fin n → ℤ)) (e : Module.End (KK O) (MvPolynomial (Fin N × Fin r) (KK O)))
    (he : IsIsoProjSet (subOps (KK O) Lt S φ) T e) :
    (∀ F ∈ Pol (KK O) r d, e F ∈ Pol (KK O) r d) ∧
    ∀ L : Submodule O (MvPolynomial (Fin N × Fin r) (KK O)),
      (∀ u ∈ UZgens (glOps (KK O) r Lt S), ∀ F ∈ L, u F ∈ L) → (latticeMultidegreePart L d).FG →
      MQ (K := KK O) (latticeMultidegreePart L d) = ⊤ →
      ∀ F ∈ Pol (KK O) r d, F ∈ L →
        ((p : KK O) ^ (N0 n * Nat.log p (2 * degIn d S + n - 1))) • e F ∈ L := by
  have hchar : CharZero (KK O) := (integral_formula_lattice_holds p n' O S0 hG).1
  have hCR : CompleteReducibilityIsotypic := complete_reducibility_of_semisimple D (Formalism.MainNotions.G.GLWeightTheory.weight_condition_from_integral_form D)
  have hRes : SubrepRestrictionRep := subrep_restriction_of_reducibility hCR
  have hRep : IsGLRep (subOps (KK O) Lt S φ) := subOps_rep Lt S φ hφ
  have hst : ∀ a b, ∀ x ∈ Pol (KK O) r d, subOps (KK O) Lt S φ a b x ∈ Pol (KK O) r d :=
    fun a b x hx => gl_operator_preserves_multidegree Lt S d (φ a) (φ b) x hx
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6⟩ := hRes (KK O) _ n (subOps (KK O) Lt S φ) hRep (Pol (KK O) r d) hst
  choose ee hee0 using hEx
  have hee : ∀ lam, IsIsoProj (subOps (KK O) Lt S φ) lam (ee lam) := fun lam => isoProj_of_set _ lam _ (hee0 lam)
  choose ee' hee' hcoe using fun lam => hR5 lam (ee lam) (hee lam)
  have hTop := hCR (KK O) _ n (subOps (KK O) Lt S φ) hRep

  have hsum : ∀ F ∈ Pol (KK O) r d, ∃ Sw : Finset (Fin n → ℤ),
      (∀ lam ∈ Sw, ∃ v : Pol (KK O) r d, IsHWV (restrictStableOperators (subOps (KK O) Lt S φ) (Pol (KK O) r d) hst) lam v) ∧
      e F = ∑ lam ∈ Sw, ee lam F := by
    intro F hF
    obtain ⟨A, hA⟩ := setProj_eq_sum _ hTop T e he ee hee F
    refine ⟨(A.filter (· ∈ T)).filter
      (fun lam => ∃ v : Pol (KK O) r d, IsHWV (restrictStableOperators (subOps (KK O) Lt S φ) (Pol (KK O) r d) hst) lam v),
      fun lam hlam => (Finset.mem_filter.1 hlam).2, ?_⟩
    rw [hA A (Finset.Subset.refl A), Finset.sum_filter
      (p := fun lam => ∃ v : Pol (KK O) r d, IsHWV (restrictStableOperators (subOps (KK O) Lt S φ) (Pol (KK O) r d) hst) lam v)]
    refine Finset.sum_congr rfl fun lam _ => ?_
    split_ifs with hv
    · rfl
    · exact hR6 lam (ee lam) (hee lam) hv F hF
  refine ⟨fun F hF => ?_, ?_⟩
  · obtain ⟨Sw, -, hs⟩ := hsum F hF
    rw [hs]
    refine Submodule.sum_mem _ fun lam _ => ?_
    rw [← hcoe lam ⟨F, hF⟩]
    exact (ee' lam ⟨F, hF⟩).2
  intro L hL hFG hMQ F hF hFL
  obtain ⟨Sw, hSw, hs⟩ := hsum F hF
  have : NeZero n := ⟨hn.ne'⟩
  have := homogeneous_multidegree_findim (K := KK O) (n := r) d
  have hwt : ∀ (mu : Fin n → ℤ) (x : Pol (KK O) r d), x ≠ 0 →
      x ∈ weightSp (restrictStableOperators (subOps (KK O) Lt S φ) (Pol (KK O) r d) hst) mu →
      ∃ m : Fin N × Fin r →₀ ℕ, (∀ i, multideg m i = d i) ∧ (wtS Lt S m) ∘ φ = mu := by
    intro mu x hx0 hx
    have h1 : (x : MvPolynomial (Fin N × Fin r) (KK O)) ≠ 0 := fun h => hx0 (Subtype.ext h)
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 h1
    refine ⟨m, ?_, subOps_wt Lt S φ mu _ ((hR2 mu x).1 hx) m hm⟩
    have h2 := (MvPolynomial.mem_restrictSupport_iff (KK O)).1 x.2
    exact h2 (by simpa using hm)
  have hdom : ∀ lam ∈ Sw, Dominant lam := fun lam hlam => by
    obtain ⟨v, hv⟩ := hSw lam hlam
    exact highest_weight_dominant_holds (KK O) _ n _ hR1 lam v hv
  have hUZ : UZLattice (O := O) (restrictStableOperators (subOps (KK O) Lt S φ) (Pol (KK O) r d) hst) (latticeMultidegreePart L d) := by
    refine ⟨?_, hFG⟩
    intro u hu x hx
    rcases hu with ⟨a, b, k, hab, rfl⟩ | ⟨a, k, rfl⟩
    · show ((divPowE _ a b k x : Pol (KK O) r d) : MvPolynomial (Fin N × Fin r) (KK O)) ∈ L
      rw [hR3]
      exact hL _ (uzgens_sub Lt S φ hφ (Or.inl ⟨a, b, k, hab, rfl⟩)) _ hx
    · show ((binomE _ a k x : Pol (KK O) r d) : MvPolynomial (Fin N × Fin r) (KK O)) ∈ L
      rw [hR4]
      exact hL _ (uzgens_sub Lt S φ hφ (Or.inr ⟨a, k, rfl⟩)) _ hx
  have key := isotypic_projector_theorem_field D p n' O S0 hG n _ _ hR1 (latticeMultidegreePart L d) hUZ hMQ Sw hdom ee'
    (fun lam _ => hee' lam) ⟨F, hF⟩ hFL
  have key2 : ((p : O) ^ (Sw.sup fun lam => N0 n * deF p n
      (ellOf (restrictStableOperators (subOps (KK O) Lt S φ) (Pol (KK O) r d) hst) (MQ (K := KK O) (latticeMultidegreePart L d)) + ellWt lam))) •
      e F ∈ L := by
    have h1 : ((∑ lam ∈ Sw, ee' lam ⟨F, hF⟩ : Pol (KK O) r d) : MvPolynomial (Fin N × Fin r) (KK O)) = e F := by
      rw [hs, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun lam _ => hcoe lam ⟨F, hF⟩
    rw [← h1]
    exact key
  have hb1 : ellOf (restrictStableOperators (subOps (KK O) Lt S φ) (Pol (KK O) r d) hst) (MQ (K := KK O) (latticeMultidegreePart L d)) ≤
      degIn d S := by
    unfold ellOf
    apply csSup_le'
    rintro k ⟨mu, hmu, nu, hnu, a, b, hab, heq⟩
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hmu
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hnu
    obtain ⟨m, hm, rfl⟩ := hwt mu x hx0 hx.1
    obtain ⟨m', hm', rfl⟩ := hwt nu y hy0 hy.1
    have h1 := polynomial_weight_difference_le Lt S d m m' hm hm' (φ a) (φ a)
    have h2 := congrFun heq a
    simp [rootW, hab] at h2
    omega
  have hb2 : ∀ lam ∈ Sw, ellWt lam ≤ degIn d S := by
    intro lam hlam
    obtain ⟨v, hv⟩ := hSw lam hlam
    obtain ⟨m, hm, rfl⟩ := hwt lam v hv.1 hv.2.1
    have h1 := polynomial_weight_difference_le Lt S d m m hm hm (φ 0) (φ (lastIdx n))
    unfold ellWt
    simp only [Function.comp_apply]
    omega
  have hle : (Sw.sup fun lam => N0 n * deF p n
      (ellOf (restrictStableOperators (subOps (KK O) Lt S φ) (Pol (KK O) r d) hst) (MQ (K := KK O) (latticeMultidegreePart L d)) + ellWt lam)) ≤
      N0 n * Nat.log p (2 * degIn d S + n - 1) := by
    refine Finset.sup_le fun lam hlam => ?_
    apply Nat.mul_le_mul_left
    unfold deF
    apply Nat.log_mono_right
    have := hb2 lam hlam
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
  rw [← prime_pow_smul_cast, hj, add_comm, pow_add, mul_smul]
  exact Submodule.smul_mem _ _ key2
end Formalism.MainNotions.G.CountingStatementReduction
