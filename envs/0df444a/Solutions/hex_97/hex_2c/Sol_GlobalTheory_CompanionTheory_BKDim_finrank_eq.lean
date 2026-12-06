-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BKDim.finrank_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:47:29.457912+00:00
-- url     : https://prove2.me/submissions/e495a459-b16b-4e4e-86eb-368fc4f17106

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_c8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComponentEquiv
import Definitions.hex_b3.hex_92.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LinearRelationExactSequenceDimStatement
import Definitions.hex_f8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_TmulOneMemDcris
import Theorems.hex_23.hex_bc.Thm_P2M_GlobalTheory_CompanionTheory_BKDim__VB_tmul_one_02948f382078
import Theorems.hex_d7.hex_67.Thm_P2M_GlobalTheory_CompanionTheory_BKDim__V_tmul_one_5894a79bcd83
import Theorems.hex_8e.hex_54.Thm_GlobalTheory_CompanionTheory_BKDim_cocycle_eq_cob
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_ff.Thm_GlobalTheory_BKRightExact_tmul_one_injective
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_3e.hex_e9.Thm_GlobalTheory_T_linear_relation_exact_sequence_dim
import Theorems.hex_a0.hex_79.Thm_P2M_GlobalTheory_DRFil__V_mem_DdR_4a0c80958f6e
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BKDim
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
namespace GlobalTheory.CompanionTheory.BKDim
theorem _root_.solution (hD : FiniteDimensional LL ↥(Dcris PD ρ)) (hR : FiniteDimensional LL ↥(DdR PD ρ))
    (hfund : ∀ x : V ⊗[Qp] B, φVB PD (LL := LL) (V := V) x = x →
      ιV PD (LL := LL) (V := V) x ∈ FilV PD (LL := LL) (V := V) 0 → ∃ v : V, x = v ⊗ₜ[Qp] (1 : B))
    (hconn : ∀ d₁ ∈ Dcris PD ρ, ∀ d₂ ∈ DdR PD ρ, ∃ (x : V ⊗[Qp] B) (y : V ⊗[Qp] BdR) (c : G → V),
      y ∈ FilV PD (LL := LL) (V := V) 0 ∧ x - φVB PD (LL := LL) (V := V) x = d₁ ∧
      ιV PD (LL := LL) (V := V) x - y = d₂ ∧ c ∈ finiteCocycles PD ρ ∧
      ∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x)
    (hlift : ∀ (c : G → V) (x : V ⊗[Qp] B), (∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x) →
      x - φVB PD (LL := LL) (V := V) x ∈ Dcris PD ρ ∧ ∃ d ∈ DdR PD ρ,
        ιV PD (LL := LL) (V := V) x - d ∈ FilV PD (LL := LL) (V := V) 0) :
    (finrank LL (FiniteCohomology PD ρ) : ℤ) = finrank LL ↥(H0V ρ) +
      ((finrank LL ↥(DdR PD ρ) : ℤ) - finrank LL ↥(DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) 0)) := by
  have hker : ∀ p : ↥(Dcris PD ρ) × ↥(DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) 0),
      bMap PD ρ p = 0 → p ∈ LinearMap.range (aMap PD ρ) := by
    rintro ⟨⟨d, hd⟩, ⟨e, he, hef⟩⟩ h
    have h1 : d - φVB PD (LL := LL) (V := V) d = 0 := congrArg (fun z => (z.1 : V ⊗[Qp] B)) h
    have h2 : ιV PD (LL := LL) (V := V) d - e = 0 := congrArg (fun z => (z.2 : V ⊗[Qp] BdR)) h
    have h2' := sub_eq_zero.1 h2
    obtain ⟨v, rfl⟩ := hfund d (sub_eq_zero.1 h1).symm (h2' ▸ hef)
    have hv : v ∈ H0V ρ := (mem_H0V_iff ρ).2 fun g =>
      GlobalTheory.BKRightExact.tmul_one_injective PD (by
        rw [← actVB_tmul_one PD ρ]; exact (mem_Dcris_iff PD ρ).1 hd g)
    refine ⟨⟨v, hv⟩, ?_⟩
    ext
    · rfl
    · simpa [aMap, ιV_tmul_one] using (ιV_tmul_one PD v).symm.trans h2'
  have hRan : LinearMap.range (aMap PD ρ) = LinearMap.ker (bMap PD ρ) := by
    refine le_antisymm ?_ fun p hp => hker p hp
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    ext
    · simp [aMap, bMap, φVB_tmul_one]
    · simp [aMap, bMap, ιV_tmul_one]
  have hInj : Function.Injective (aMap PD ρ) := by
    intro u v h
    exact Subtype.ext (GlobalTheory.BKRightExact.tmul_one_injective PD
      (congrArg (fun z => (z.1 : V ⊗[Qp] B)) h))
  have hAll : ∀ n, ∃ q, (n, q) ∈ relR PD ρ := by
    rintro ⟨⟨d₁, h₁⟩, ⟨d₂, h₂⟩⟩
    obtain ⟨x, y, c, hy, e1, e2, hc, hcx⟩ := hconn d₁ h₁ d₂ h₂
    exact ⟨Submodule.Quotient.mk ⟨c, hc⟩, x, y, ⟨c, hc⟩, hy, e1, e2, hcx, rfl⟩
  have hOnto : ∀ q, ∃ n, (n, q) ∈ relR PD ρ := by
    intro q
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨-, x, hx⟩ := c.2
    obtain ⟨h1, d, hd, hy⟩ := hlift c x hx
    exact ⟨(⟨_, h1⟩, ⟨d, hd⟩), x, _, c, hy, rfl, by simp, hx, rfl⟩
  have hZero : ∀ q, ((0 : ↥(Dcris PD ρ) × ↥(DdR PD ρ)), q) ∈ relR PD ρ → q = 0 := by
    rintro q ⟨x, y, c, hy, e1, e2, hc, rfl⟩
    have e1' : x - φVB PD (LL := LL) (V := V) x = 0 := e1
    have e2' : ιV PD (LL := LL) (V := V) x - y = 0 := e2
    obtain ⟨v, hv⟩ := hfund x (sub_eq_zero.1 e1').symm (sub_eq_zero.1 e2' ▸ hy)
    exact (Submodule.Quotient.mk_eq_zero _).2 (cocycle_eq_cob PD ρ hc hv)
  have hBack : ∀ n, (n, (0 : FiniteCohomology PD ρ)) ∈ relR PD ρ ↔ n ∈ LinearMap.range (bMap PD ρ) := by
    intro n
    constructor
    · rintro ⟨x, y, c, hy, e1, e2, hc, hq⟩
      obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).1 hq
      have hcv : ∀ g, actVB PD ρ g (x - v ⊗ₜ[Qp] (1 : B)) = x - v ⊗ₜ[Qp] (1 : B) := by
        intro g
        have h1 : (c : G → V) g = ρ g v - v := (congrFun hv g).symm
        have h2 := hc g
        rw [h1, sub_tmul, ← actVB_tmul_one PD ρ] at h2
        rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
        exact h2.symm
      have hd : x - v ⊗ₜ[Qp] (1 : B) ∈ Dcris PD ρ := (mem_Dcris_iff PD ρ).2 hcv
      have hιd : ιV PD (LL := LL) (V := V) (x - v ⊗ₜ[Qp] (1 : B)) - n.2 =
          y - v ⊗ₜ[Qp] (1 : BdR) := by
        rw [map_sub, ιV_tmul_one, ← e2]; abel
      have hmem : y - v ⊗ₜ[Qp] (1 : BdR) ∈ DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) 0 :=
        ⟨hιd ▸ Submodule.sub_mem _ (GlobalTheory.DRFil.ιV_mem_DdR PD ρ hd) n.2.2,
          Submodule.sub_mem _ hy (tmul_one_mem_FilV PD v)⟩
      refine ⟨(⟨_, hd⟩, ⟨_, hmem⟩), ?_⟩
      ext
      · change (x - v ⊗ₜ[Qp] (1 : B)) - φVB PD (LL := LL) (V := V) (x - v ⊗ₜ[Qp] (1 : B)) = _
        rw [map_sub, φVB_tmul_one, ← e1]; abel
      · change ιV PD (LL := LL) (V := V) (x - v ⊗ₜ[Qp] (1 : B)) - (y - v ⊗ₜ[Qp] (1 : BdR)) = _
        rw [← hιd]; abel
    · rintro ⟨⟨⟨d, hd⟩, ⟨e, he, hef⟩⟩, rfl⟩
      refine ⟨d, e, 0, hef, rfl, rfl, fun g => ?_, rfl⟩
      rw [(mem_Dcris_iff PD ρ).1 hd g]
      simp
  obtain ⟨-, hcount⟩ := GlobalTheory.T.linear_relation_exact_sequence_dim LL _ _ _ _ (aMap PD ρ) (bMap PD ρ) (relR PD ρ) hInj hRan hAll
    hOnto hZero hBack
  rw [Module.finrank_prod, Module.finrank_prod] at hcount
  omega
end GlobalTheory.CompanionTheory.BKDim
