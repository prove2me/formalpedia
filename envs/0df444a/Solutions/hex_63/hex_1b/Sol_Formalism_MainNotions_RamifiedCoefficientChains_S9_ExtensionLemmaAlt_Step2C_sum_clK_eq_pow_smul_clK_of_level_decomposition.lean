-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2C.sum_clK_eq_pow_smul_clK_of_level_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:05:36.53513+00:00
-- url     : https://prove2.me/submissions/ac27b659-3a23-40ea-915b-15b9e45f0940

import Definitions.hex_42.hex_9a.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantLetterIdempotentOfFixed
import Definitions.hex_ac.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoboundaryMemInvariantCocycles
import Theorems.hex_c4.hex_d8.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_Step2C_coboundary_mem_invariant_cocycles
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_01.hex_5f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_Step2L_gamma_frobenius_comm
import Theorems.hex_e2.hex_81.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_Step2L_uniformizerLattice_delta_fixed
import Theorems.hex_7f.hex_fa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_Step2L_uniformizerLattice_sub
import Theorems.hex_38.hex_88.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_Step2L_uniformizerLattice_zero
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_95.hex_0f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_inPN_add
import Theorems.hex_6c.hex_86.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_inPN_smul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_d9.hex_0a.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_mem_Z1D__iff_4ed34c1da627
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2C
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN)
open Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2L
open Formalism.MainNotions.N.Pv.LocalLengthBound
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2C
theorem _root_.solution [NeZero n] (M s σ : ℕ) (ev : Finset (ZMod n)) (hgam : W.gamK = W.gam)
    (hπ : W.π₀ ∈ W.AΔ)
    (hF2 : ∀ w, InPN W T M w → ∃! z, InPN W T M z ∧ W.φD T z - z = w)
    (hF3 : ∀ (i : ZMod n) (x : ↥(W.wachCocyclesDelta T)), DL W T i (x : W.DD T × W.DD T).1 →
      InPN W T M (x : W.DD T × W.DD T).2 → InPN W T M (x : W.DD T × W.DD T).1 → W.clK T x = 0)
    (hcob : ∀ x : ↥(W.wachCocyclesDelta T), (∃ m : W.DD T, (∀ δ ∈ W.DelF, W.γD T δ m = m) ∧
      (x : W.DD T × W.DD T) = (W.φD T m - m, W.γD T W.gamK m - m)) → W.clK T x = 0)
    (yz : ↥(W.wachCocyclesDelta T)) (mE : W.DD T) (hmE : ∀ δ ∈ W.DelF, W.γD T δ mE = mE)
    (Y : ZMod n → W.DD T) (x : ZMod n → ↥(W.wachCocyclesDelta T))
    (hY1 : ((PD.p : ℕ) : O) ^ s • (yz : W.DD T × W.DD T).1 + (W.φD T mE - mE) = ∑ c ∈ ev, Y c)
    (hY2 : InPN W T M (((PD.p : ℕ) : O) ^ s • (yz : W.DD T × W.DD T).2 + (W.γ T mE - mE)))
    (hYg : ∀ c ∈ ev, InPN W T M (W.γ T (Y c) - Y c))
    (hYΔ : ∀ c ∈ ev, ∀ δ ∈ W.DelF, W.γD T δ (Y c) = Y c)
    (hx1 : ∀ c ∈ ev, DL W T (c + 1) ((x c : W.DD T × W.DD T).1 - ((PD.p : ℕ) : O) ^ σ • Y c) ∧
      InPN W T M ((x c : W.DD T × W.DD T).1 - ((PD.p : ℕ) : O) ^ σ • Y c))
    (hx2 : ∀ c ∈ ev, InPN W T M (x c : W.DD T × W.DD T).2) :
    ∑ c ∈ ev, W.clK T (x c) = ((PD.p : ℕ) : O) ^ (s + σ) • W.clK T yz := by
  have hγ : W.γ T = W.γD T W.gamK := by rw [hgam]; rfl

  have hZex : ∀ c, ∃ z, c ∈ ev → InPN W T M z ∧ W.φD T z - z = W.γ T (Y c) - Y c := by
    intro c
    by_cases hc : c ∈ ev
    · obtain ⟨z, hz⟩ := (hF2 _ (hYg c hc)).exists
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => (hc h).elim⟩
  choose Z hZ using hZex
  have hCmem : ∀ c (hc : c ∈ ev), ((Y c, Z c) : W.DD T × W.DD T) ∈ W.wachCocyclesDelta T := by
    intro c hc
    refine (RL.mem_Z1DΔ_iff W T _).2 ⟨?_, fun δ hδ => ⟨hYΔ c hc δ hδ, ?_⟩⟩
    · simp only
      rw [← hγ, (hZ c hc).2]
    · exact uniformizerLattice_delta_fixed W T hπ (hZ c hc).1 δ hδ
  obtain ⟨C, hC⟩ : ∃ C : ZMod n → ↥(W.wachCocyclesDelta T), ∀ c (hc : c ∈ ev),
      (C c : W.DD T × W.DD T) = (Y c, Z c) :=
    ⟨fun c => if hc : c ∈ ev then ⟨(Y c, Z c), hCmem c hc⟩ else 0, fun c hc => by simp [hc]⟩

  have hxc : ∀ c ∈ ev, W.clK T (x c) = ((PD.p : ℕ) : O) ^ σ • W.clK T (C c) := by
    intro c hc
    have h0 := hF3 (c + 1) (x c - ((PD.p : ℕ) : O) ^ σ • C c)
      (by simpa [hC c hc] using (hx1 c hc).1)
      (by simpa [hC c hc] using
        (uniformizerLattice_sub W T (hx2 c hc) (Formalism.MainNotions.RamifiedCoefficientChains.S9.inPN_smul W T (((PD.p : ℕ) : O) ^ σ) (hZ c hc).1)))
      (by simpa [hC c hc] using (hx1 c hc).2)
    have e := (W.clK T).map_sub (x c) (((PD.p : ℕ) : O) ^ σ • C c)
    have e' := (W.clK T).map_smul (((PD.p : ℕ) : O) ^ σ) (C c)
    have h1 := e.symm.trans h0
    rw [sub_eq_zero] at h1
    exact h1.trans e'

  let cb : ↥(W.wachCocyclesDelta T) := ⟨_, coboundary_mem_invariant_cocycles W T hmE⟩
  have hsum : ∑ c ∈ ev, C c = ((PD.p : ℕ) : O) ^ s • yz + cb := by
    have hyz := ((RL.mem_Z1DΔ_iff W T _).1 yz.2).1
    apply Subtype.ext
    rw [Submodule.coe_sum]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, Finset.sum_congr rfl (fun c hc => congrArg Prod.fst (hC c hc))]
      simp only [Submodule.coe_add, Submodule.coe_smul, Prod.fst_add, Prod.smul_fst, cb]
      exact hY1.symm
    · rw [Prod.snd_sum, Finset.sum_congr rfl (fun c hc => congrArg Prod.snd (hC c hc))]
      simp only [Submodule.coe_add, Submodule.coe_smul, Prod.snd_add, Prod.smul_snd, cb]
      rw [← hγ]
      have hw : InPN W T M (W.γ T (∑ c ∈ ev, Y c) - ∑ c ∈ ev, Y c) := by
        rw [map_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_induction _ _ (fun a b ha hb => Formalism.MainNotions.RamifiedCoefficientChains.S9.inPN_add W T ha hb)
          (uniformizerLattice_zero W T M) (fun c hc => hYg c hc)
      refine (hF2 _ hw).unique ⟨?_, ?_⟩ ⟨hY2, ?_⟩
      · exact Finset.sum_induction _ _ (fun a b ha hb => Formalism.MainNotions.RamifiedCoefficientChains.S9.inPN_add W T ha hb)
          (uniformizerLattice_zero W T M) (fun c hc => (hZ c hc).1)
      · rw [map_sum, ← Finset.sum_sub_distrib, map_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c hc => (hZ c hc).2
      · rw [← hY1]
        have hyz' : W.γ T (yz : W.DD T × W.DD T).1 - (yz : W.DD T × W.DD T).1 =
            W.φD T (yz : W.DD T × W.DD T).2 - (yz : W.DD T × W.DD T).2 := by rw [hγ]; exact hyz
        simp only [map_add, map_sub, map_smul, gamma_frobenius_comm]
        have e : ((PD.p : ℕ) : O) ^ s • W.γ T (yz : W.DD T × W.DD T).1 =
            ((PD.p : ℕ) : O) ^ s • (yz : W.DD T × W.DD T).1 +
              ((PD.p : ℕ) : O) ^ s • (W.φD T (yz : W.DD T × W.DD T).2 - (yz : W.DD T × W.DD T).2) := by
          rw [← hyz', smul_sub]; abel
        rw [e, smul_sub]
        abel
  have hcb : W.clK T cb = 0 := hcob cb ⟨mE, hmE, rfl⟩
  have e1 : W.clK T (∑ c ∈ ev, C c) = ∑ c ∈ ev, W.clK T (C c) := map_sum (W.clK T) _ _
  have e3 := congrArg (W.clK T) hsum
  have e2 : W.clK T (((PD.p : ℕ) : O) ^ s • yz + cb) = ((PD.p : ℕ) : O) ^ s • W.clK T yz := by
    have h1 := (W.clK T).map_add (((PD.p : ℕ) : O) ^ s • yz) cb
    have h2 := (W.clK T).map_smul (((PD.p : ℕ) : O) ^ s) yz
    rw [hcb, add_zero] at h1
    exact h1.trans h2
  calc ∑ c ∈ ev, W.clK T (x c) = ∑ c ∈ ev, ((PD.p : ℕ) : O) ^ σ • W.clK T (C c) :=
        Finset.sum_congr rfl hxc
    _ = ((PD.p : ℕ) : O) ^ σ • ∑ c ∈ ev, W.clK T (C c) := (Finset.smul_sum ..).symm
    _ = ((PD.p : ℕ) : O) ^ σ • W.clK T (∑ c ∈ ev, C c) := by rw [e1]
    _ = ((PD.p : ℕ) : O) ^ σ • W.clK T (((PD.p : ℕ) : O) ^ s • yz + cb) :=
        congrArg (fun u => ((PD.p : ℕ) : O) ^ σ • u) e3
    _ = ((PD.p : ℕ) : O) ^ σ • (((PD.p : ℕ) : O) ^ s • W.clK T yz) :=
        congrArg (fun u => ((PD.p : ℕ) : O) ^ σ • u) e2
    _ = ((PD.p : ℕ) : O) ^ (s + σ) • W.clK T yz := by rw [smul_smul, ← pow_add, add_comm σ s]
end Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2C
