-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevC.mono_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:32.1655+00:00
-- url     : https://prove2.me/submissions/6481cfa4-4bd1-474f-a6b0-86c0790c663f

import Definitions.hex_d6.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemOfSecEq
import Definitions.hex_66.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdPsUnitE
import Theorems.hex_ee.hex_96.Thm_Formalism_MainNotions_UnusedSlot80_LevC_prod_ps_unitE
import Theorems.hex_9f.hex_75.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevC_prod_succ___9132bf266a84
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_98.hex_7d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevC__E_alg_6d53a2e7848d
import Theorems.hex_f6.hex_7d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_ps_mem_A__f9d601f1e702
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.PhiPowers
variable [IsDomain O] [NeZero n]
namespace Formalism.MainNotions.UnusedSlot80.LevC
theorem _root_.solution (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (A : ArcP n) (a : ZMod n) (e : ℕ) (α : ℕ → ℤ)
    (g : W.EE) (hg : InId W (a + 1) (e + 1) α g)
    (hα : ∀ s, s < e → -(A.Hs a e s : ℤ) ≤ α (s + 1)) (N H : ℕ) (hN : H + (-(α 0)).toNat ≤ N)
    {s₁ : LetA O n} (hs₁ : s₁ ∈ W.AΔ) :
    ∃ vv ∈ W.AΔ, ∃ g' : W.EE,
      algebraMap (LetA O n) W.EE (ps W 0 ^ N * s₁) * g =
        algebraMap (LetA O n) W.EE (ps W 0 ^ H * vv) * W.φE g' ∧
      InId W a e (fun s => α (s + 1)) g' ∧ InFr W a 1 (abelian₂ W A a e) g' := by
  obtain ⟨u, hu, hgu⟩ := hg
  set num' : LetA O n := ∏ s ∈ Finset.range e, ps W s ^ (α (s + 1)).toNat with hnum'
  set den' : LetA O n := ∏ s ∈ Finset.range e, ps W s ^ (-(α (s + 1))).toNat with hden'
  have hnum := prod_succ_φ W e (fun s => (α s).toNat)
  have hden := prod_succ_φ W e (fun s => (-(α s)).toNat)
  obtain ⟨D, hD⟩ := prod_ps_unitE W hR e (fun s => (-(α (s + 1))).toNat)
  set ι : W.EE := ((D⁻¹ : W.EEˣ) : W.EE) with hιdef
  have hι : ι * algebraMap (LetA O n) W.EE den' = 1 := by rw [hden', ← hD]; exact Units.inv_mul D
  have hp0Δ : ps W 0 ∈ W.AΔ := ps_mem_AΔ W hR.1 0
  set E0 : ℕ := (-(α 0)).toNat with hE0
  set F0 : ℕ := (α 0).toNat with hF0
  refine ⟨ps W 0 ^ (N + F0 - E0 - H) * s₁ * u, W.AΔ.mul_mem (W.AΔ.mul_mem (W.AΔ.pow_mem hp0Δ _) hs₁) hu,
    algebraMap (LetA O n) W.EE (letE a * num') * ι, ?_, ?_, ?_⟩
  ·
    obtain ⟨Dd, hDd⟩ := prod_ps_unitE W hR (e + 1) (fun s => (-(α s)).toNat)
    have hcan : ∀ y z : W.EE, algebraMap (LetA O n) W.EE
        (∏ s ∈ Finset.range (e + 1), ps W s ^ (-(α s)).toNat) * y =
        algebraMap (LetA O n) W.EE (∏ s ∈ Finset.range (e + 1), ps W s ^ (-(α s)).toNat) * z → y = z := by
      intro y z h
      rw [← hDd] at h
      have := congrArg (fun w => ((Dd⁻¹ : W.EEˣ) : W.EE) * w) h
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using this
    apply hcan
    have hφι : W.φE ι * algebraMap (LetA O n) W.EE (W.φA den') = 1 := by
      rw [← φE_alg, ← map_mul, hι, map_one]
    have hl : W.φA (letE a : LetA O n) = letE (a + 1) := by
      have := φA_letE W (a + 1); rwa [show a + 1 - 1 = a by ring] at this
    have hexp : N + F0 = E0 + H + (N + F0 - E0 - H) := by omega
    rw [hnum, hden] at hgu
    simp only [map_mul, map_pow] at hgu
    rw [hden]
    simp only [map_mul, map_pow, φE_alg, hl]
    have e1 : algebraMap (LetA O n) W.EE (ps W 0) ^ N * algebraMap (LetA O n) W.EE (ps W 0) ^ F0 =
        algebraMap (LetA O n) W.EE (ps W 0) ^ E0 * algebraMap (LetA O n) W.EE (ps W 0) ^ H *
          algebraMap (LetA O n) W.EE (ps W 0) ^ (N + F0 - E0 - H) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← hexp]
    rw [hden'] at hφι
    rw [hnum'] at *
    linear_combination (algebraMap (LetA O n) W.EE (ps W 0) ^ N * algebraMap (LetA O n) W.EE s₁) * hgu +
      (algebraMap (LetA O n) W.EE s₁ * algebraMap (LetA O n) W.EE u *
        algebraMap (LetA O n) W.EE (letE (a + 1)) *
        algebraMap (LetA O n) W.EE (W.φA (∏ s ∈ Finset.range e, ps W s ^ (α (s + 1)).toNat))) * e1 -
      (algebraMap (LetA O n) W.EE (ps W 0) ^ E0 * algebraMap (LetA O n) W.EE (ps W 0) ^ H *
        algebraMap (LetA O n) W.EE (ps W 0) ^ (N + F0 - E0 - H) * algebraMap (LetA O n) W.EE s₁ *
        algebraMap (LetA O n) W.EE u * algebraMap (LetA O n) W.EE (letE (a + 1)) *
        algebraMap (LetA O n) W.EE (W.φA (∏ s ∈ Finset.range e, ps W s ^ (α (s + 1)).toNat))) * hφι
  ·
    refine ⟨1, W.AΔ.one_mem, ?_⟩
    show algebraMap (LetA O n) W.EE den' * (algebraMap (LetA O n) W.EE (letE a * num') * ι) =
      algebraMap (LetA O n) W.EE (letE a * num' * 1)
    rw [mul_one, mul_comm (algebraMap (LetA O n) W.EE (letE a * num')), ← mul_assoc,
      mul_comm (algebraMap (LetA O n) W.EE den'), hι, one_mul]
  ·
    have hle : ∀ s ∈ Finset.range e, (-(α (s + 1))).toNat ≤ A.Hs a e s := by
      intro s hs
      have := hα s (Finset.mem_range.1 hs)
      omega
    set R : LetA O n := ∏ s ∈ Finset.range e, ps W s ^ (A.Hs a e s - (-(α (s + 1))).toNat) with hRdef
    refine ⟨R * num', W.AΔ.mul_mem (W.AΔ.prod_mem fun s _ => W.AΔ.pow_mem (ps_mem_AΔ W hR.1 s) _)
        (W.AΔ.prod_mem fun s _ => W.AΔ.pow_mem (ps_mem_AΔ W hR.1 s) _), ?_⟩
    have hsplit : abelian₂ W A a e = den' * R := by
      rw [hden', hRdef, abelian₂, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s hs => ?_
      rw [← pow_add, Nat.add_sub_cancel' (hle s hs)]
    rw [hsplit]
    simp only [map_mul, mul_one]
    linear_combination (algebraMap (LetA O n) W.EE R * algebraMap (LetA O n) W.EE (letE a) *
      algebraMap (LetA O n) W.EE num') * hι
end Formalism.MainNotions.UnusedSlot80.LevC
