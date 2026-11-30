-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.KL.levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:43:57.529833+00:00
-- url     : https://prove2.me/submissions/4368b89f-5b3a-42b6-b558-82493a973ebd

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_43.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlgebraMapUnitZpow
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Theorems.hex_91.hex_6d.Thm_Formalism_MainNotions_UnusedSlot80_KL_inId_aeval
import Theorems.hex_50.hex_f4.Thm_Formalism_MainNotions_UnusedSlot80_KL_aeval_lE
import Theorems.hex_8f.hex_d2.Thm_Formalism_MainNotions_UnusedSlot80_KL_step
import Theorems.hex_bb.hex_16.Thm_Formalism_MainNotions_UnusedSlot80_KL_lE_add
import Theorems.hex_95.hex_71.Thm_Formalism_MainNotions_UnusedSlot80_KL_aeval_mul_apply
import Theorems.hex_7c.hex_20.Thm_Formalism_MainNotions_UnusedSlot80_KL_Ico_succ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
namespace Formalism.MainNotions.UnusedSlot80.KL
theorem _root_.solution (hU : PsUnitE W) (hC : PsCoprime W) (hG : LevGrad W) (hS : PsStable W)
    (hπ : W.π₀ ∈ W.AΔ) (ell : ℕ) (JS : Finset ℤ) (a : ZMod n) (α : ℕ → ℤ) (s : ℕ) (hs : s < ell)
    (f : W.EE) (hf : InId W a ell α f) :
    (α s ∈ JS → α s ≠ 0 →
      ∃ κ : ℕ, InId W a ell (Function.update α s (α s + 1)) (lE W κ * PPγ W ell JS f)) ∧
    (α s = 0 →
      ∃ κ : ℕ, InId W a ell (Function.update α s 1) (lE W κ * PPγ W ell JS (W.γE W.gam f - f))) ∧
    (∀ N : ℕ, ∃ κ : ℕ, InId W a ell (Function.update α s (α s + N))
      (lE W κ * Polynomial.aeval ((W.γE W.gam).toLinearMap : Module.End O W.EE)
        (∏ i ∈ Finset.Ico (α s) (α s + N), (Polynomial.X ^ (PD.p ^ ell) -
          Polynomial.C (((W.χΓ W.gam) ^ (i * (PD.p : ℤ) ^ ell) : Oˣ) : O))) f)) := by
  set F : ℤ → Polynomial O := fun i => Polynomial.X ^ (PD.p ^ ell) -
    Polynomial.C (((W.χΓ W.gam) ^ (i * (PD.p : ℤ) ^ ell) : Oˣ) : O) with hF
  set S : Polynomial O := ∑ k ∈ Finset.range (PD.p ^ ell), Polynomial.X ^ k
  have hPPO : PPO W ell JS = (∏ i ∈ JS.erase 0, F i) * S := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hJ h0
    obtain ⟨κ, hκ⟩ := step W hU hC hG hS hπ hs hf
    refine ⟨κ, ?_⟩
    have hmem : α s ∈ JS.erase 0 := Finset.mem_erase.2 ⟨h0, hJ⟩
    have e : PPO W ell JS = ((∏ i ∈ (JS.erase 0).erase (α s), F i) * S) * F (α s) := by
      rw [hPPO, ← Finset.mul_prod_erase _ _ hmem]; ring
    unfold PPγ
    rw [e, aeval_mul_apply, ← aeval_lE]
    exact inId_aeval W hS _ _ hκ
  · intro h0
    obtain ⟨κ, hκ⟩ := step W hU hC hG hS hπ hs hf
    rw [h0, zero_add] at hκ
    refine ⟨κ, ?_⟩
    have e1 : W.γE W.gam f - f =
        Polynomial.aeval ((W.γE W.gam).toLinearMap : Module.End O W.EE) (Polynomial.X - 1 : Polynomial O) f := by
      simp
    have e2 : PPO W ell JS * (Polynomial.X - 1 : Polynomial O) = (∏ i ∈ JS.erase 0, F i) * F 0 := by
      rw [hPPO, mul_assoc, geom_sum_mul]; simp [hF]
    unfold PPγ
    rw [e1, ← aeval_mul_apply, e2, aeval_mul_apply, ← aeval_lE]
    exact inId_aeval W hS _ _ hκ
  · intro N
    induction N with
    | zero =>
      refine ⟨0, ?_⟩
      simp only [Nat.cast_zero, add_zero, Finset.Ico_self, Finset.prod_empty, map_one,
        Module.End.one_apply, Function.update_eq_self]
      simpa [lE] using hf
    | succ N ih =>
      obtain ⟨κ, hκ⟩ := ih
      obtain ⟨κ', hκ'⟩ := step W hU hC hG hS hπ hs hκ
      rw [Function.update_self, Function.update_idem] at hκ'
      refine ⟨κ' + κ, ?_⟩
      have hnot : α s + N ∉ Finset.Ico (α s) (α s + N) := by simp
      rw [Ico_succ, Finset.prod_insert hnot, aeval_mul_apply, lE_add, mul_assoc, ← aeval_lE]
      have : α s + ((N + 1 : ℕ) : ℤ) = α s + N + 1 := by push_cast; ring
      rw [this]
      exact hκ'
end Formalism.MainNotions.UnusedSlot80.KL
