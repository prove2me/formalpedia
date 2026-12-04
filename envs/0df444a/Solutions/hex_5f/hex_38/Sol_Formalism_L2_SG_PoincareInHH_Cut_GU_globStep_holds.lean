-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.GU.globStep_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:53:57.545344+00:00
-- url     : https://prove2.me/submissions/98ec5461-488b-4861-b7d2-a03ebfc9e0db

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_60.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLatOfLattice
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_69.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuGlob
import Theorems.hex_3e.hex_5c.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_hermitian_e0_congruent
import Theorems.hex_68.hex_95.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_hermitian_f0_congruent
import Theorems.hex_2f.hex_2c.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_hermitian_z0_congruent
import Theorems.hex_ce.hex_50.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_mL_exists
import Theorems.hex_42.hex_63.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_yu_stable
import Theorems.hex_d1.hex_70.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_hatv_sub
import Theorems.hex_5d.hex_db.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_hatv_smul
import Theorems.hex_1d.hex_b9.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_hatv_Y
import Theorems.hex_aa.hex_41.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_inv_g_cancel
import Theorems.hex_50.hex_fb.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_dm1_apply
import Theorems.hex_67.hex_3f.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_q_aut
import Theorems.hex_00.hex_05.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_q_powB
import Theorems.hex_ae.hex_6e.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_q_pow_one
import Theorems.hex_f7.hex_35.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_q_fix
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b2.hex_ca.Thm_Formalism_L2_SG_LemmaN_exists_prime_over
import Theorems.hex_11.hex_f7.Thm_Formalism_L2_SG_LemmaN_lemmaNcGlob_of_exists
import Theorems.hex_8b.hex_49.Thm_Formalism_L2_SG_Pf_map_eq_of_iff
import Theorems.hex_04.hex_b3.Thm_Formalism_L2_SG_Pf_mem_qLat
import Theorems.hex_1b.hex_5c.Thm_Formalism_L2_SG_Pf_modulus_g_ne_zero
import Theorems.hex_b6.hex_47.Thm_Formalism_L2_SG_Pf_orth_map_bl
import Theorems.hex_fd.hex_08.Thm_Formalism_L2_SG_Pf_qLat_isLattice
import Theorems.hex_00.hex_1a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_mul
import Theorems.hex_37.hex_b5.Thm_Formalism_L2_SG_PoincareInHH_Cut_decomp
import Theorems.hex_a8.hex_9a.Thm_Formalism_L2_SG_PoincareInHH_Cut_eR_mem_fix
import Theorems.hex_e8.hex_ab.Thm_Formalism_L2_SG_PoincareInHH_Cut_fR_mem_fix
import Theorems.hex_2b.hex_47.Thm_Formalism_L2_SG_PoincareInHH_Cut_fmat_eq_one_of_fix
import Theorems.hex_5f.hex_95.Thm_Formalism_L2_SG_PoincareInHH_Cut_gf_eq_one_of_snd
import Theorems.hex_b4.hex_18.Thm_Formalism_L2_SG_PoincareInHH_Cut_inclInjC
import Theorems.hex_4e.hex_99.Thm_Formalism_L2_SG_PoincareInHH_Cut_latOfLattice_holds
import Theorems.hex_94.hex_e0.Thm_Formalism_L2_SG_PoincareInHH_Cut_matE_inclC
import Theorems.hex_37.hex_1c.Thm_Formalism_L2_SG_PoincareInHH_Cut_matE_isomC
import Theorems.hex_8e.hex_06.Thm_Formalism_L2_SG_PoincareInHH_Cut_zR_mem_fix
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_84.hex_bb.Thm_P2M_Formalism_L2_SG_PoincareInHH_Cut_fmat_one__7d3ca5701a3e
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
open Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
set_option maxHeartbeats 800000
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
theorem _root_.solution (hK : X.LevelSubgroupCharacter) : GlobalCondition X u hK := by
  intro _hL hC h γ hγ hfo
  obtain ⟨hGF, hH⟩ := Subgroup.mem_inf.1 γ.2
  have hGF' : (γ : X.B.I.GA) ∈ X.B.I.GFset := hGF
  obtain ⟨M, hM, -, hf⟩ := hGF'
  have hfin := (Subgroup.mem_prod.1 hH).2
  set δ := matEC X M with hδ
  have hincl : ∀ y, incl X.B.I (X.crd (δ y)) = X.B.I.fmat (γ : X.B.I.GA).2 *ᵥ incl X.B.I (X.crd y) :=
    fun y => by rw [hδ, matE_inclC, hf]
  have hinj : ∀ y y' : (VS D).V, incl X.B.I (X.crd y) = incl X.B.I (X.crd y') → y = y' := by
    intro y y' h1
    apply X.bas.equivFun.injective
    funext i
    exact X.ιE.symm.injective (inclInjC X (congrFun h1 i))
  have hfix : ∀ y, X.crd y ∈ fixSet X u → δ y = y := fun y hy =>
    hinj _ _ (by rw [hincl]; exact hfin _ hy)
  have hδiso : δ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := matE_isomC X M hM
  clear_value δ
  obtain ⟨Λ, hΛ, hΛlat⟩ := latOfLattice_holds X u h
  haveI := hΛlat
  have hκ' : (X.xu u)⁻¹ * ((h : X.B.I.Gf)⁻¹ * ((iotaF X u γ : Hfin X u) : X.B.I.Gf) * h) * X.xu u ∈ X.K2 := by
    simpa [Ku] using hγ
  have hκ : (X.xu u)⁻¹ * ((h : X.B.I.Gf)⁻¹ * (γ : X.B.I.GA).2 * h) * X.xu u ∈ X.K2 := hκ'
  have hmemΛ : ∀ w, w ∈ Λ ↔ hatv X u h w ∈ X.B.I.Lf := by
    intro w; rw [← SetLike.mem_coe, hΛ]; rfl
  have hPκ : X.B.I.fmat ((X.xu u)⁻¹ * ((h : X.B.I.Gf)⁻¹ * (γ : X.B.I.GA).2 * h) * X.xu u) *
      X.B.I.fmat ((h : X.B.I.Gf) * X.xu u)⁻¹ = X.B.I.fmat ((h : X.B.I.Gf) * X.xu u)⁻¹ * X.B.I.fmat (γ : X.B.I.GA).2 := by
    have e : (X.xu u)⁻¹ * ((h : X.B.I.Gf)⁻¹ * (γ : X.B.I.GA).2 * h) * X.xu u * ((h : X.B.I.Gf) * X.xu u)⁻¹ =
        ((h : X.B.I.Gf) * X.xu u)⁻¹ * (γ : X.B.I.GA).2 := by group
    rw [← fmat_mul, ← fmat_mul, e]
  have hδΛ : ∀ v, δ v ∈ Λ ↔ v ∈ Λ := by
    intro v
    rw [hmemΛ, hmemΛ]
    unfold hatv
    rw [hincl, mulVec_mulVec, ← hPκ, ← mulVec_mulVec]
    exact ((hκ.1 _)).symm
  have hUfix : ∀ w ∈ Submodule.span D.host.E (Set.range X.eX ∪ Set.range X.fY ∪ {X.zu u}), δ w = w := by
    have hle : Submodule.span D.host.E (Set.range X.eX ∪ Set.range X.fY ∪ {X.zu u}) ≤
        LinearMap.ker ((δ : (VS D).V →ₗ[D.host.E] (VS D).V) - LinearMap.id) := by
      rw [Submodule.span_le]
      rintro w ((⟨a, rfl⟩ | ⟨a, rfl⟩) | hz)
      · simp [hfix _ (eR_mem_fix X u a)]
      · simp [hfix _ (fR_mem_fix X u a)]
      · rw [Set.mem_singleton_iff.1 hz]; simp [hfix _ (zR_mem_fix X u)]
    intro w hw
    have := hle hw
    simpa [sub_eq_zero] using this
  set U : Submodule D.host.E (VS D).V := Submodule.span D.host.E (Set.range X.eX ∪ Set.range X.fY ∪ {X.zu u}) with hU
  set W := orth (VS D) U with hWdef
  have hUmap : U.map (δ : (VS D).V →ₗ[D.host.E] (VS D).V) = U := map_eq_of_iff fun w => by
    constructor
    · intro hw
      have e : δ w = w := δ.injective (hUfix _ hw)
      rw [← e]; exact hw
    · intro hw; rw [hUfix w hw]; exact hw
  have hWmap : W.map (δ : (VS D).V →ₗ[D.host.E] (VS D).V) = W := by
    rw [orth_map_bl hδiso U, hUmap]
  have hX : (⊥ : Submodule D.host.E (VS D).V).map (δ : (VS D).V →ₗ[D.host.E] (VS D).V) = ⊥ := Submodule.map_bot _

  have hη : (h : X.B.I.Gf)⁻¹ * (γ : X.B.I.GA).2 * h ∈ Hfin X u := mul_mem (mul_mem (inv_mem h.2) hfin) h.2
  have hunipY := hC _ hκ (hK.2.2.1 _ hκ) (Yu X u) (fun v hv => hv.1)
    (yu_stable X u _ hη hκ.1)
    (fun v hv => ⟨fun a => ⟨hermitian_e0_congruent X u hv a, hermitian_f0_congruent X u hv a⟩, hermitian_z0_congruent X u hv⟩)

  have hA1 : ∀ y, hatv X u h (dm1 δ y) = (X.B.I.fmat ((X.xu u)⁻¹ * ((h : X.B.I.Gf)⁻¹ * (γ : X.B.I.GA).2 * h) * X.xu u) - 1) *ᵥ
      hatv X u h y := by
    intro y
    rw [dm1_apply, hatv_sub, sub_mulVec, one_mulVec]
    congr 1
    unfold hatv
    rw [hincl, mulVec_mulVec, mulVec_mulVec, hPκ]
  have hApow : ∀ j : ℕ, ∀ y, hatv X u h (((dm1 δ) ^ j) y) =
      ((X.B.I.fmat ((X.xu u)⁻¹ * ((h : X.B.I.Gf)⁻¹ * (γ : X.B.I.GA).2 * h) * X.xu u) - 1) ^ j) *ᵥ hatv X u h y := by
    intro j
    induction j with
    | zero => intro y; rw [pow_zero, pow_zero, one_mulVec]; rfl
    | succ j ih =>
      intro y
      rw [pow_succ, Module.End.mul_apply, ih, hA1, pow_succ, ← mulVec_mulVec]
  have hAW : ∀ w ∈ W, dm1 δ w ∈ W := by
    intro w hw
    rw [dm1_apply]; exact sub_mem ((mem_of_map_eq hWmap w).2 hw) hw
  have hApowW : ∀ j : ℕ, ∀ w ∈ W, ((dm1 δ) ^ j) w ∈ W := by
    intro j
    induction j with
    | zero => intro w hw; rw [pow_zero]; exact hw
    | succ j ih => intro w hw; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hAW w hw)
  have hg0 : (X.B.g : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (modulus_g_ne_zero X)
  have hkey : ∀ y ∈ Λ, y ∈ W → ∃ z' ∈ Λ, z' ∈ W ∧ ((dm1 δ) ^ D.R.k) y = ((X.B.g : ℕ) : 𝓞 D.host.E) • z' := by
    intro y hyΛ hyW
    have h1 := hunipY (hatv X u h y) (hatv_Y X u h y ((hmemΛ y).1 hyΛ) hyW)
    rw [← hApow] at h1
    obtain ⟨x, hx, hxe⟩ := mL_exists X h1
    refine ⟨((X.B.g : D.host.E)⁻¹) • ((dm1 δ) ^ D.R.k) y, ?_, W.smul_mem _ (hApowW _ _ hyW), ?_⟩
    · rw [hmemΛ, hatv_smul, hxe, smul_smul, inv_g_cancel, one_smul]; exact hx
    · rw [← algebraMap_smul D.host.E ((X.B.g : ℕ) : 𝓞 D.host.E), map_natCast, smul_smul, mul_inv_cancel₀ hg0,
        one_smul]

  have hlat := qLat_isLattice Λ W ⊥
  have haut := q_aut δ W hWmap hX Λ hδΛ
  have hunip : ∀ PP : Ideal (𝓞 D.host.E), ((X.B.g : ℕ) : 𝓞 D.host.E) ∈ PP →
      Formalism.L2.Col.UnipMod PP (qLat Λ W ⊥) (qEquiv δ W ⊥ hWmap hX) := by
    intro PP hPP
    refine ⟨haut, D.R.k, fun q hq => ?_⟩
    obtain ⟨w, hwΛ, rfl⟩ := mem_qLat.1 hq
    obtain ⟨z', hz'Λ, hz'W, hz'e⟩ := hkey w hwΛ w.2
    have e := q_powB δ W hWmap hX D.R.k w ⟨((X.B.g : ℕ) : 𝓞 D.host.E) • z', W.smul_of_tower_mem _ hz'W⟩ hz'e.symm
    show ((dm1 (qEquiv δ W ⊥ hWmap hX)) ^ D.R.k) (Submodule.Quotient.mk w) ∈ _
    rw [e]
    have hmk : (Submodule.Quotient.mk ⟨((X.B.g : ℕ) : 𝓞 D.host.E) • z', W.smul_of_tower_mem _ hz'W⟩ : QW W ⊥) =
        ((X.B.g : ℕ) : 𝓞 D.host.E) • (Submodule.Quotient.mk ⟨z', hz'W⟩ : QW W ⊥) := by
      rw [← Submodule.Quotient.mk_smul]
      rfl
    rw [hmk]
    exact Submodule.smul_mem_smul hPP (mem_qLat.2 ⟨⟨z', hz'W⟩, hz'Λ, rfl⟩)

  obtain ⟨m, hm, hγm⟩ := isOfFinOrder_iff_pow_eq_one.1 hfo
  have hγ2 : ((γ : X.B.I.GA).2) ^ m = 1 := by
    have := congrArg (fun x : Gam X u => ((x : X.B.I.GA)).2) hγm
    simpa using this
  have hpowI : ∀ j : ℕ, ∀ y, incl X.B.I (X.crd ((δ ^ j) y)) =
      X.B.I.fmat ((γ : X.B.I.GA).2 ^ j) *ᵥ incl X.B.I (X.crd y) := by
    intro j
    induction j with
    | zero => intro y; rw [pow_zero, pow_zero, fmat_one', one_mulVec]; rfl
    | succ j ih =>
      intro y
      rw [pow_succ, LinearEquiv.mul_apply, ih, hincl, mulVec_mulVec, ← fmat_mul, pow_succ]
  have hδm : ∀ y, (δ ^ m) y = y := fun y => hinj _ _ (by rw [hpowI, hγ2, fmat_one', one_mulVec])
  have hQfin : IsOfFinOrder (qEquiv δ W ⊥ hWmap hX) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, q_pow_one δ W hWmap hX m hδm⟩

  obtain ⟨P₁, hP₁, hg₁P⟩ := Formalism.L2.SG.LemmaN.exists_prime_over D.host.E (D.host.g_prime 0)
  obtain ⟨P₂, hP₂, hg₂P⟩ := Formalism.L2.SG.LemmaN.exists_prime_over D.host.E (D.host.g_prime 1)
  have hmul : ((X.B.g : ℕ) : 𝓞 D.host.E) = ((D.host.g 0 : ℕ) : 𝓞 D.host.E) * ((D.host.g 1 : ℕ) : 𝓞 D.host.E) := by
    rw [X.g_eq, Nat.cast_mul]
  have hone := Formalism.L2.SG.LemmaN.lemmaNcGlob_of_exists D.host.E (QW W ⊥) (qLat Λ W ⊥) hlat _ hQfin
    (D.host.g_prime 0) (D.host.g_prime 1) D.host.g_ne hP₁.ne_top hP₂.ne_top hg₁P hg₂P
    (hunip P₁ (by rw [hmul]; exact Ideal.mul_mem_right _ _ hg₁P))
    (hunip P₂ (by rw [hmul]; exact Ideal.mul_mem_left _ _ hg₂P))
  have hWfix := q_fix δ W hWmap hX hone
  have hall : ∀ v, δ v = v := by
    intro v
    obtain ⟨s, hs, hws⟩ := Formalism.L2.SG.PoincareInHH.Cut.decomp X u v
    have e : v = (v - s) + s := by abel
    rw [e, map_add, hWfix _ hws, hUfix s hs]
  have h2 : (γ : X.B.I.GA).2 = 1 := by
    apply fmat_eq_one_of_fix X
    intro y
    rw [← hincl, hall]
  exact Subtype.ext (gf_eq_one_of_snd X (γ : X.B.I.GA) hGF h2)
end Formalism.L2.SG.PoincareInHH.Cut.GU
