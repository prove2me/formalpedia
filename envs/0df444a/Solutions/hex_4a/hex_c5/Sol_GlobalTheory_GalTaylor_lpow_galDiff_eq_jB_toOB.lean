-- Prove2me | solution 1 for GlobalTheory.GalTaylor.lpow_galDiff_eq_jB_toOB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:32:40.867027+00:00
-- url     : https://prove2.me/submissions/0ba41cc5-aabb-4998-827c-28d08c798a00

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensorStatement
import Definitions.hex_f5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowGaloisSubOneMemTensorAcrisImage
import Theorems.hex_85.hex_1b.Thm_GlobalTheory_GalTaylor_actB_smul
import Theorems.hex_0d.hex_f7.Thm_GlobalTheory_GalTaylor_taylor_iC
import Theorems.hex_d6.hex_48.Thm_GlobalTheory_GalTaylor_toBcris_of_mem
import Theorems.hex_45.hex_57.Thm_GlobalTheory_GalTaylor_descConn_xiExt
import Theorems.hex_a2.hex_66.Thm_GlobalTheory_GalTaylor_descConn_mem
import Theorems.hex_37.hex_7f.Thm_GlobalTheory_GalTaylor_exists_pow_smul_mem_MM
import Theorems.hex_f9.hex_a9.Thm_GlobalTheory_GalTaylor_exists_pow_smul_mem_Mext
import Theorems.hex_14.hex_d0.Thm_GlobalTheory_GalTaylor_toBcris_xiExt
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6d.hex_1e.Thm_GlobalTheory_BKReal_dpow_zero
import Theorems.hex_c8.hex_c4.Thm_GlobalTheory_BKReal_galOB_toOB
import Theorems.hex_fc.hex_aa.Thm_GlobalTheory_BK_BKDat_conn_mem_MM
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_06.hex_d3.Thm_GlobalTheory_BK_PhiMod_ext_mono
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_85.hex_9d.Thm_GlobalTheory_BK_cst_single
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
import Theorems.hex_e9.hex_91.Thm_GlobalTheory_BK_mem_vecs
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_81.hex_20.Thm_GlobalTheory_Decompl_Near_cancel
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete
import Theorems.hex_b9.hex_ba.Thm_GlobalTheory_Prism_Realises_finite
import Theorems.hex_35.hex_b5.Thm_GlobalTheory_T_breuilKisin_section_trivialises_invertPrime_tensor
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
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
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.GalTaylor
namespace GlobalTheory.GalTaylor
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] [TameDescentExponentData K l e a] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e), l ≠ 2 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (η H : ℕ) (D : BKDat O K l e a ι η H) (T : LocLat (Gl l) ℚ_[l] K O) (R : GalDat t ϖ (sQ l) D T) (σ : D.MMl) (c : ℕ), (l : K) ^ c • D.conn σ.1 ∈ D.MM → ∀ g : Gl l, sQ l g ∈ GK (ϖ.field a) → ∃ z : ι → OCr l O, (l : O) ^ c • (actB (sQ l) T g (R.jB (toBcris t ϖ D.toPhiMod σ)) - R.jB (toBcris t ϖ D.toPhiMod σ)) = R.jB fun i => toOB l O (z i) := by
  intro l _ a e _ _ O K _ _ _ _ _ _ _ _ _ _ t ϖ _ ι _ _ η H D T R σ c hc g hg
  haveI : FiniteDimensional ℚ_[l] K := TameDescentExponentData.finite (K := K) (l := l) (e := e) (a := a)
  haveI : CompleteSpace K := FiniteDimensional.complete ℚ_[l] K
  let g' : ↥(GK (ϖ.field a)) := ⟨sQ l g, hg⟩
  have hxi := (GlobalTheory.T.breuilKisin_section_trivialises_invertPrime_tensor O K l e a ι D.toPhiMod).2
  have nsm : ∀ (n : ℕ) (v : Vec K a ι), (l : K) ^ n • v = (l ^ n) • v := fun n v => by
    rw [← Nat.cast_smul_eq_nsmul K, Nat.cast_pow]

  have hxj : ∀ j : ι, D.toPhiMod.xi (fun _ => Pi.single j 1) ∈ D.toPhiMod.MMl := fun j => by
    rw [PhiMod.xi_apply, cst_single, hxi]
    exact mem_tot.2 fun τ => mem_vecs.2 fun i => by
      simp only [bas, Pi.single_apply]
      split_ifs <;> simp
  let X : ι → ι → OB l O := fun j => toBcris t ϖ D.toPhiMod ⟨_, hxj j⟩
  have hv : ∀ j, actB (sQ l) T g (R.jB (X j)) = R.jB (X j) := fun j => R.horiz g hg _ (hxj j)

  obtain ⟨w, hw⟩ := D.toPhiMod.xiExt.surjective σ.1
  have hwM : w ∈ D.toPhiMod.Mext (invL l (S O K e)) := (hxi w).1 (hw ▸ σ.2)
  obtain ⟨n₁, hn₁⟩ := exists_pow_smul_mem_Mext D.toPhiMod hwM
  choose m₀ hm₀ using fun j => exists_pow_smul_mem_MM D.toPhiMod (hxj j)
  set n₂ := Finset.univ.sup m₀ with hn₂
  have hX2 : ∀ j, (l : K) ^ n₂ • D.toPhiMod.xi (fun _ => Pi.single j 1) ∈ D.toPhiMod.MM := fun j =>
    hm₀ j n₂ (Finset.le_sup (Finset.mem_univ j))
  set W : Vec K a ι := (l : K) ^ n₁ • w with hWdef
  have hWS : ∀ τ j, W τ j ∈ S O K e := hn₁ n₁ le_rfl
  have hWσ : D.toPhiMod.xiExt W = (l : K) ^ n₁ • σ.1 := by rw [hWdef, map_smul, hw]
  have hWM : D.toPhiMod.xiExt W ∈ D.toPhiMod.MMl := by rw [hWσ, nsm]; exact nsmul_mem σ.2 _

  let Wi : ℕ → Vec K a ι := fun i τ j => descN K (i + 1) (W τ j)
  have hWi : ∀ i τ j, Wi i τ j ∈ S O K e := fun i τ j => descN_mem_S e (i + 1) (hWS τ j)
  have hWiM : ∀ i, D.toPhiMod.xiExt (Wi i) ∈ D.toPhiMod.MMl := fun i =>
    (hxi _).2 (mem_tot.2 fun τ => mem_vecs.2 fun j => le_away _ _ (hWi i τ j))
  let Pi' : ℕ → Vec K a ι := fun i => Polynomial.aeval D.toPhiMod.conn (descPochhammer K (i + 1)) σ.1
  have hPi : ∀ i, (l : K) ^ c • Pi' i ∈ D.toPhiMod.MM := fun i =>
    descConn_mem D.toPhiMod (fun m hm => D.conn_mem_MM hm) hc i
  have hxiWi : ∀ i, D.toPhiMod.xiExt (Wi i) = (l : K) ^ n₁ • Pi' i := fun i => by
    rw [← descConn_xiExt, hWσ, map_smul]
  let y : ℕ → ι → OCr l O := fun i => toCris t ϖ D.toPhiMod ⟨_, hPi i⟩
  let u : ι → ι → OCr l O := fun j => toCris t ϖ D.toPhiMod ⟨_, hX2 j⟩
  let Y : ℕ → ι → OB l O := fun i => toBcris t ϖ D.toPhiMod ⟨_, hWiM i⟩
  have hF : ∀ i k, (l : OB l O) ^ c * Y i k = (l : OB l O) ^ n₁ * toOB l O (y i k) := fun i k => by
    have hsub : (l ^ c) • (⟨D.toPhiMod.xiExt (Wi i), hWiM i⟩ : D.toPhiMod.MMl) =
        (l ^ n₁) • (⟨(l : K) ^ c • Pi' i, D.toPhiMod.ext_mono (le_away _ _) (hPi i)⟩ : D.toPhiMod.MMl) := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_nsmul, hxiWi]
      rw [← nsm, ← nsm, smul_smul, smul_smul, mul_comm]
    have := congrArg (fun x => toBcris t ϖ D.toPhiMod x k) hsub
    simp only [map_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow] at this
    rw [this, toBcris_of_mem t ϖ D.toPhiMod (hPi i)]
  have hG : ∀ j k, (l : OB l O) ^ n₂ * X j k = toOB l O (u j k) := fun j k => by
    have hsub : (l ^ n₂) • (⟨_, hxj j⟩ : D.toPhiMod.MMl) =
        (⟨(l : K) ^ n₂ • D.toPhiMod.xi (fun _ => Pi.single j 1), D.toPhiMod.ext_mono (le_away _ _) (hX2 j)⟩ : D.toPhiMod.MMl) := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_nsmul]
      rw [← nsm]
    have := congrArg (fun x => toBcris t ϖ D.toPhiMod x k) hsub
    simp only [map_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow] at this
    rw [this, toBcris_of_mem t ϖ D.toPhiMod (hX2 j)]

  let β : ι → OCr l O := fun j => ϖ.iC t K fun τ => ⟨W τ j, hWS τ j⟩
  have hA : ∀ k, toBcris t ϖ D.toPhiMod σ k * (l : OB l O) ^ n₁ = ∑ j, toOB l O (β j) * X j k := fun k => by
    have hsub : (l ^ n₁) • σ = (⟨D.toPhiMod.xiExt W, hWM⟩ : D.toPhiMod.MMl) := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_nsmul, hWσ]
      rw [← nsm]
    have := congrArg (fun x => toBcris t ϖ D.toPhiMod x k) hsub
    simp only [map_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow] at this
    rw [mul_comm, this, toBcris_xiExt t ϖ D.toPhiMod hWS hWM hxj k]
  have hb : (l ^ n₁) • R.jB (toBcris t ϖ D.toPhiMod σ) = ∑ j, toOB l O (β j) • R.jB (X j) := by
    rw [← map_nsmul]
    simp only [← LinearEquiv.map_smul, ← map_sum]
    congr 1
    funext k
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, Finset.sum_apply, smul_eq_mul]
    rw [mul_comm, hA k]
  have hgb : (l ^ n₁) • (actB (sQ l) T g (R.jB (toBcris t ϖ D.toPhiMod σ)) - R.jB (toBcris t ϖ D.toPhiMod σ)) =
      ∑ j, toOB l O (galOCr O (sQ l g) (β j) - β j) • R.jB (X j) := by
    rw [nsmul_sub, ← map_nsmul, hb, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [actB_smul, hv, galOB_toOB, map_sub, sub_smul]

  choose M₀ hM₀ using fun j => taylor_iC t ϖ g' (fun τ => ⟨W τ j, hWS τ j⟩) (n₁ + n₂)
  set M := Finset.univ.sup M₀ with hM
  have hε : ∀ j, ∃ ε : OCr l O, galOCr O (sQ l g) (β j) - β j = ∑ i ∈ Finset.range M,
      ϖ.muDiv a O g' (i + 1) * ϖ.iC t K (fun τ => ⟨Wi i τ j, hWi i τ j⟩) + (l : OCr l O) ^ (n₁ + n₂) * ε := by
    intro j
    obtain ⟨ε, hε⟩ := hM₀ j (M + 1) ((Finset.le_sup (Finset.mem_univ j)).trans (Nat.le_succ _))
    refine ⟨ε, ?_⟩
    rw [Finset.sum_range_succ'] at hε
    have h0 : ϖ.muDiv a O g' 0 * ϖ.iC t K (fun τ => ⟨descN K 0 (W τ j), descN_mem_S e 0 (hWS τ j)⟩) = β j := by
      have h1 : ϖ.muDiv a O g' 0 = 1 := by
        simp [PiSys.muDiv, dpow_zero, Algebra.TensorProduct.one_def]
      rw [h1, one_mul]
      congr 1
      funext τ
      exact Subtype.ext (by simp [descN])
    rw [h0] at hε
    linear_combination hε
  choose ε hε using hε
  let z : ι → OCr l O := fun k => ∑ i ∈ Finset.range M, ϖ.muDiv a O g' (i + 1) * y i k +
    (l : OCr l O) ^ c * ∑ j, ε j * u j k
  refine ⟨z, ?_⟩
  have cancel : ∀ (N : ℕ) (A B : TW (OB l O) T), (l ^ N) • A = (l ^ N) • B → A = B := by
    intro N A B h
    rw [← Nat.cast_smul_eq_nsmul (OB l O), ← Nat.cast_smul_eq_nsmul (OB l O), Nat.cast_pow] at h
    exact ((isUnit_l_OB (l := l) (O := O)).pow N).smul_left_cancel.1 h
  have key : ∀ k, (l : OB l O) ^ n₂ * (l : OB l O) ^ c *
      ∑ j, toOB l O (galOCr O (sQ l g) (β j) - β j) * X j k =
      (l : OB l O) ^ (n₁ + n₂) * toOB l O (z k) := fun k => by
    have hstar : ∑ j, toOB l O (galOCr O (sQ l g) (β j) - β j) * X j k =
        ∑ i ∈ Finset.range M, toOB l O (ϖ.muDiv a O g' (i + 1)) * Y i k +
          (l : OB l O) ^ (n₁ + n₂) * ∑ j, toOB l O (ε j) * X j k := by
      simp only [hε, map_add, map_sum, map_mul, map_pow, map_natCast, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show Y i k = _ from toBcris_xiExt t ϖ D.toPhiMod (hWi i) (hWiM i) hxj k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    have hF' : (∑ i ∈ Finset.range M, toOB l O (ϖ.muDiv a O g' (i + 1)) * Y i k) * (l : OB l O) ^ c =
        (l : OB l O) ^ n₁ * ∑ i ∈ Finset.range M, toOB l O (ϖ.muDiv a O g' (i + 1)) * toOB l O (y i k) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination toOB l O (ϖ.muDiv a O g' (i + 1)) * hF i k
    have hG' : (∑ j, toOB l O (ε j) * X j k) * (l : OB l O) ^ n₂ =
        ∑ j, toOB l O (ε j) * toOB l O (u j k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      linear_combination toOB l O (ε j) * hG j k
    have hz : toOB l O (z k) = ∑ i ∈ Finset.range M, toOB l O (ϖ.muDiv a O g' (i + 1)) * toOB l O (y i k) +
        (l : OB l O) ^ c * ∑ j, toOB l O (ε j) * toOB l O (u j k) := by
      simp only [z, map_add, map_sum, map_mul, map_pow, map_natCast]
    rw [hstar, hz]
    linear_combination (l : OB l O) ^ n₂ * hF' + (l : OB l O) ^ (n₁ + n₂) * (l : OB l O) ^ c * hG'
  apply cancel (n₁ + n₂)
  have e1 : (l : O) ^ c • (actB (sQ l) T g (R.jB (toBcris t ϖ D.toPhiMod σ)) - R.jB (toBcris t ϖ D.toPhiMod σ)) =
      (l ^ c) • (actB (sQ l) T g (R.jB (toBcris t ϖ D.toPhiMod σ)) - R.jB (toBcris t ϖ D.toPhiMod σ)) := by
    rw [← Nat.cast_smul_eq_nsmul O, Nat.cast_pow]
  rw [e1, smul_smul, show l ^ (n₁ + n₂) * l ^ c = (l ^ n₂ * l ^ c) * l ^ n₁ by ring, ← smul_smul, hgb]
  have eL : (l ^ n₂ * l ^ c) • ∑ j, toOB l O (galOCr O (sQ l g) (β j) - β j) • R.jB (X j) =
      R.jB ((l ^ n₂ * l ^ c) • ∑ j, toOB l O (galOCr O (sQ l g) (β j) - β j) • X j) := by
    rw [map_nsmul, map_sum]
    simp only [LinearEquiv.map_smul]
  have eR : (l ^ (n₁ + n₂)) • R.jB (fun i => toOB l O (z i)) =
      R.jB ((l ^ (n₁ + n₂)) • fun i => toOB l O (z i)) := (map_nsmul _ _ _).symm
  rw [eL, eR]
  congr 1
  funext k
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, Finset.sum_apply, smul_eq_mul]
  linear_combination key k
end GlobalTheory.GalTaylor
