-- Prove2me | solution 1 for PoleLengthBounds.grBound_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:50:55.198671+00:00
-- url     : https://prove2.me/submissions/22951654-9ba6-4ba9-a3f6-15dc2c017aaf

import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_d9.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_LenPiU
import Definitions.hex_c0.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_FkFilt
import Definitions.hex_e8.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGenerators
import Definitions.hex_bc.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanLeBound
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_97.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseMemHK
import Theorems.hex_94.hex_f2.Thm_PoleLengthBounds_JK_anti
import Theorems.hex_40.hex_6f.Thm_PoleLengthBounds_Uk_inj
import Theorems.hex_46.hex_7d.Thm_PoleLengthBounds_vals_eq_U
import Theorems.hex_b1.hex_0d.Thm_PoleLengthBounds_phi_tau
import Theorems.hex_fc.hex_7e.Thm_PoleLengthBounds_phi_toWK
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0e.hex_3e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_prod_sfr_mem
import Theorems.hex_70.hex_8a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_reduction_eq_zero_iff_mem_ideal_smul
import Theorems.hex_1e.hex_8d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_toWK_eq_zero_iff
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2a.hex_61.Thm_PoleLengthBounds_fkFilt_holds
import Theorems.hex_3e.hex_31.Thm_PoleLengthBounds_lenPiU_holds
import Theorems.hex_69.hex_7e.Thm_PoleLengthBounds_taylorSpanGenerators
import Theorems.hex_11.hex_57.Thm_PoleLengthBounds_taylorSpanLeBound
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
namespace PoleLengthBounds
theorem _root_.solution (hTR : TaylorRep) (hTH : TaylorHasse) (hHS : HasseSmul) (hHV : HasseVan) (hUI : UInj)
    (hUB : UBall) (hAR : AARep) : GrBound := by
  intro D B P j X ka wL wF G la Q S CRm T c hOk hth hw hI
  classical
  refine ⟨phi G la hHS hHV T,
    fun k => (Submodule.pi Set.univ fun _ : ↥(mon D j k) => Q.A0).map (Uk G la k),
    fun k => (Submodule.pi Set.univ fun _ : ↥(mon D j k) =>
      Submodule.span (Op X la G.N) (Set.range (tL G la))).map (Uk G la k), ?_, ?_, ?_, ?_⟩
  ·
    intro k x hx0
    by_cases hk : k < a0 D j T
    · obtain ⟨x, hxF⟩ := x
      have hxF' := hxF
      rw [Fk_eq, Submodule.mem_map] at hxF'
      obtain ⟨y, hy, rfl⟩ := hxF'
      have e : phi G la hHS hHV T k ⟨toWKo G la (a0 D j T) y, hxF⟩ = vals G la k y :=
        phi_toWK G la hHS hHV T k hk y hy hxF
      obtain ⟨cf, hcf⟩ := hTR G la k y hy
      rw [e, vals_eq_U G la hTH k y cf hcf] at hx0
      have hb := (injective_iff_map_eq_zero _).1 (Uk_inj G la hUI Q S CRm T c hOk hw k) _ hx0
      have hmem : ∀ α ∈ mon D j k, ym G la α • cf α ∈ JK G la (k + 1) := by
        intro α hα
        have h1 : toA0K X la G.w wF (cf α) = 0 := congrFun hb ⟨α, hα⟩
        rw [reduction_eq_zero_iff_mem_ideal_smul] at h1
        have h2 : ym G la α ∈ Jid X la G.w ^ k := by
          have := prod_sfr_mem X la G.w α
          rwa [Finset.Nat.mem_antidiagonalTuple.1 hα] at this
        have h3 := Submodule.smul_mem_smul h2 h1
        rw [JK, pow_succ, Submodule.mul_smul]
        exact h3
      have hy1 : y ∈ JK G la (k + 1) := by
        have := Submodule.add_mem _ hcf (Submodule.sum_mem _ hmem)
        rwa [sub_add_cancel] at this
      show toWKo G la (a0 D j T) y ∈ Fk G la T (k + 1)
      rw [Fk_eq]
      exact Submodule.mem_map_of_mem hy1
    · have hF := fkFilt_holds G la T
      have h1 : (x : WK X la G.w wF (a0 D j T)) ∈ Fk G la T (a0 D j T) := hF.1 (not_lt.1 hk) x.2
      rw [hF.2.2, Submodule.mem_bot] at h1
      rw [h1]
      exact Submodule.zero_mem _
  ·
    intro k hk x hxA
    obtain ⟨x, hxF⟩ := x
    obtain ⟨x', hx'1, hx'2⟩ := hAR G la Q S CRm T c hOk hw x hxA
    have hxF' := hxF
    rw [Fk_eq, Submodule.mem_map] at hxF'
    obtain ⟨y, hy, hyx⟩ := hxF'
    have hd0 : toWK X la G.w wF (a0 D j T) (x' - y) = 0 := by
      rw [map_sub, hx'1, ← hyx]
      exact sub_self _
    have hd : x' - y ∈ JK G la (a0 D j T) := (toWK_eq_zero_iff X la G.w wF _ _).1 hd0
    have hx' : x' ∈ JK G la k := by
      have := Submodule.add_mem _ hy (JK_anti G la hk.le hd)
      rwa [add_sub_cancel] at this
    subst hx'1
    have e : phi G la hHS hHV T k ⟨toWK X la G.w wF (a0 D j T) x', hxF⟩ = vals G la k x' :=
      phi_toWK G la hHS hHV T k hk x' hx' hxF
    rw [e]
    obtain ⟨cf, hcf⟩ := hTR G la k x' hx'
    rw [vals_eq_U G la hTH k x' cf hcf]
    refine Submodule.mem_map_of_mem ?_
    rw [Submodule.mem_pi]
    intro a _
    refine hUB G la Q S CRm T c hOk hw a.1 _ fun jj => ?_
    have h5 := hTH G la k x' cf hcf jj a.1 a.2 (hasse_mem_HK G la _ x')
    have h6 := hx'2 (bcol jj a.1) (by rw [bcol_sum, Finset.Nat.mem_antidiagonalTuple.1 a.2]; omega)
      (hasse_mem_HK G la _ x')
    rw [h5] at h6
    exact h6
  ·
    intro k hk v hv
    rw [Submodule.mem_map] at hv
    obtain ⟨b, hb, rfl⟩ := hv
    rw [Submodule.mem_pi] at hb
    have hc : ∀ a : ↥(mon D j k), ∃ cc : Fin G.del → Op X la G.N, ∑ i, cc i • tL G la i = b a :=
      fun a => (Submodule.mem_span_range_iff_exists_fun _).1 (hb a (Set.mem_univ a))
    choose cc hcc using hc
    have hg : ∀ (a : ↥(mon D j k)) (i : Fin G.del), ∃ (x : ↥(HK X la G.w wF)) (cg : ↥(HK X la G.w wF)),
        toWK X la G.w wF (a0 D j T) x ∈ firstLength_le_prime_bound G la T ∧ x = ym G la a.1 • cg ∧ toA0K X la G.w wF cg = tL G la i :=
      fun a i => taylorSpanGenerators G la T k hk a.1 a.2 i
    choose xg cg hxN hxe hcg using hg
    have hxJ : ∀ a i, xg a i ∈ JK G la k := by
      intro a i
      rw [hxe a i]
      refine Submodule.smul_mem_smul ?_ Submodule.mem_top
      have := prod_sfr_mem X la G.w a.1
      rwa [Finset.Nat.mem_antidiagonalTuple.1 a.2] at this
    have hpsi : ∀ a i, psi G la hHS k ⟨xg a i, hxJ a i⟩ = Uk G la k (Pi.single a (tL G la i)) := by
      intro a i
      show vals G la k (xg a i) = _
      have hcf : xg a i - ∑ β ∈ mon D j k, ym G la β • (fun β => if β = a.1 then cg a i else 0) β ∈
          JK G la (k + 1) := by
        simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.coe_mem, ↓reduceIte]
        rw [← hxe a i, sub_self]
        exact Submodule.zero_mem _
      rw [vals_eq_U G la hTH k _ _ hcf]
      congr 1
      funext a'
      by_cases h : a' = a
      · subst h
        simp [hcg]
      · have h' : (a' : Fin (WeightFamilies.dimY D j) → ℕ) ≠ a := fun e => h (Subtype.ext e)
        simp [h, h']
    let Yo : ↥(JKo G la k) := ∑ a, ∑ i, cc a i • (⟨xg a i, hxJ a i⟩ : ↥(JKo G la k))
    have hN : ((tau G la T k Yo : ↥(Fk G la T k)) : WK X la G.w wF (a0 D j T)) ∈ firstLength_le_prime_bound G la T := by
      show toWKo G la (a0 D j T) (Yo : ↥(HK X la G.w wF)) ∈ firstLength_le_prime_bound G la T
      simp only [Yo, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
      exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hxN a i)
    refine ⟨tau G la T k Yo, Submodule.mem_inf.2 ⟨hN, taylorSpanLeBound G la Q S CRm T c hOk hw hth hN⟩, ?_⟩
    rw [phi_tau G la hHS hHV T k hk]
    have hY : psi G la hHS k Yo = Uk G la k (∑ a, ∑ i, cc a i • Pi.single a (tL G la i)) := by
      simp only [Yo, map_sum, map_smul, hpsi]
    rw [hY]
    congr 1
    funext a'
    rw [← hcc a', Finset.sum_apply, Finset.sum_eq_single a']
    · simp [Finset.sum_apply]
    · intro a _ hne
      simp [Finset.sum_apply, Ne.symm hne]
    · simp
  ·
    intro k _
    have e := lenPiU_holds (Op X la G.N) (SectionSheafQuotient X la G.w wF) (Vg G la) ↥(mon D j k) Q.A0
      (Submodule.span (Op X la G.N) (Set.range (tL G la))) (Uk G la k) (Uk_inj G la hUI Q S CRm T c hOk hw k)
    rw [e, Fintype.card_coe]
    push_cast
    rw [ENat.natCast_toNat hI]
    exact le_rfl
end PoleLengthBounds
