-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.coreH_sol_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:35:35.230635+00:00
-- url     : https://prove2.me/submissions/6edde098-ddc6-4215-a6f5-bf185d473080

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_f2.hex_58.Thm_Formalism_MainNotions_LiftingTheory_frame_bd_iff
import Theorems.hex_dc.hex_53.Thm_P2M_Formalism_MainNotions_LiftingTheory_frame____inj_0c2a73cb35af
import Theorems.hex_53.hex_c2.Thm_Formalism_MainNotions_LiftingTheory_frame_vecB_smul
import Theorems.hex_cd.hex_d6.Thm_Formalism_MainNotions_LiftingTheory_frame_vecB_mem
import Theorems.hex_82.hex_1a.Thm_Formalism_MainNotions_LiftingTheory_frame_red
import Theorems.hex_c8.hex_70.Thm_Formalism_MainNotions_LiftingTheory_frame_aH_succ
import Theorems.hex_a2.hex_f4.Thm_Formalism_MainNotions_LiftingTheory_frame_aH_mono
import Theorems.hex_af.hex_58.Thm_Formalism_MainNotions_LiftingTheory_frame_exists_k
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n)
    (hw : ∃ w : (LetA O n)ˣ, W.π₀ = (w : LetA O n) * letπ ^ (PD.p - 1)) (hπΔ : W.π₀ ∈ W.AΔ)
    (h1 : ∀ (r : ℕ) (x : W.DD T), InNΔi W T i x → ∃ x', InNΔi W T i x' ∧
      W.γ T (W.π₀ ^ r • x) - W.π₀ ^ r • x =
        (u₁ W ^ r - 1) • (W.π₀ ^ r • x) + W.π₀ ^ (r + 1) • x')
    (h2 : ∀ r : ℕ, 1 ≤ r →
      v (algebraMap O LL (u₁ W ^ r - 1)) = ((1 + padicValNat PD.p r : ℕ) : WithTop ℚ))
    (hO1 : ∀ y : O, 0 ≤ v (algebraMap O LL y))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ y : O, algebraMap O LL y = x)
    {d : ℕ} (b : Fin d → W.DD T) (hb : IsFrameΔ W T i b) (z : W.DD T) (c : ℕ → Fin d → LL)
    (hc : IsSol W T i b z c) (hc0 : ∀ m, 0 ≤ v (c 0 m)) : ∀ r m, Bd W r (c r m) := by
  have : Fact PD.p.Prime := ⟨PD.hp⟩
  have hp0 : (PD.p : LL) ≠ 0 := by
    intro h
    have h' := W.v_l
    rw [h, v.map_zero] at h'
    exact absurd h' (by simp)
  have hpk : ∀ k : ℕ, 0 ≤ v ((PD.p : LL) ^ k) := fun k => by
    have := hO1 ((PD.p : O) ^ k)
    simpa using this
  have hup : ∀ (k k' : ℕ) (x : LL), k ≤ k' → 0 ≤ v ((PD.p : LL) ^ k * x) →
      0 ≤ v ((PD.p : LL) ^ k' * x) := by
    intro k k' x hk h0
    have e : (PD.p : LL) ^ k' * x = (PD.p : LL) ^ (k' - k) * ((PD.p : LL) ^ k * x) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    rw [e, v.map_mul]
    exact add_nonneg (hpk _) h0
  suffices H : ∀ r m, 0 ≤ v ((PD.p : LL) ^ Formalism.RepresentationBoundsCohomology.N2.aH PD.p r * c r m) from
    fun r m => (frame_bd_iff W r _).2 (H r m)
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    cases r with
    | zero =>
      intro m
      simpa [Formalism.RepresentationBoundsCohomology.N2.aH] using hc0 m
    | succ s =>
      intro m₀
      set a := Formalism.RepresentationBoundsCohomology.N2.aH PD.p s with ha
      have hlow : ∀ j m, ∃ y : O, j < s + 1 → algebraMap O LL y = (PD.p : LL) ^ a * c j m := by
        intro j m
        by_cases hj : j < s + 1
        · obtain ⟨y, hy⟩ := hO2 ((PD.p : LL) ^ a * c j m)
            (hup _ _ _ (frame_aH_mono PD.p (Nat.lt_succ_iff.1 hj)) (ih j hj m))
          exact ⟨y, fun _ => hy⟩
        · exact ⟨0, fun h => absurd h hj⟩
      choose y' hy' using hlow
      choose km hkm using fun m => frame_exists_k W (c (s + 1) m)
      set K := a + ∑ m, km m with hK
      have haK : a ≤ K := Nat.le_add_right _ _
      have htop : ∀ m, ∃ y : O, algebraMap O LL y = (PD.p : LL) ^ K * c (s + 1) m := by
        intro m
        refine hO2 _ (hup _ _ _ ?_ (hkm m))
        exact le_trans (Finset.single_le_sum (f := km) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m))
          (Nat.le_add_left _ _)
      choose yt hyt using htop
      let y : ℕ → Fin d → O := fun j m => if j < s + 1 then (PD.p : O) ^ (K - a) * y' j m else yt m
      have hy : ∀ j < s + 1 + 1, ∀ m, algebraMap O LL (y j m) = (PD.p : LL) ^ K * c j m := by
        intro j hj m
        by_cases hj' : j < s + 1
        · simp only [y, if_pos hj', map_mul, map_pow, map_natCast, hy' j m hj']
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel haK]
        · obtain rfl : j = s + 1 := by omega
          simp only [y, if_neg hj']
          exact hyt m
      obtain ⟨x₁, hx₁, e₁⟩ := hc (s + 1 + 1) K y hy
      obtain ⟨x₀, hx₀, e₀⟩ := hc (s + 1) a y' (fun j hj m => hy' j m hj)
      set S₀ := ∑ r ∈ Finset.range (s + 1), W.π₀ ^ r • vecB W T b (y' r) with hS₀
      have hS : ∑ r ∈ Finset.range (s + 1), W.π₀ ^ r • vecB W T b (y r) =
          ((PD.p : ℕ) : O) ^ (K - a) • S₀ := by
        rw [hS₀, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hyj : y j = fun m => ((PD.p : ℕ) : O) ^ (K - a) * y' j m := by
          funext m
          simp only [y, if_pos (Finset.mem_range.1 hj)]
        rw [hyj, frame_vecB_smul, smul_comm]
      have hyt' : y (s + 1) = yt := by
        funext m
        simp only [y, if_neg (lt_irrefl _)]
      rw [Finset.sum_range_succ, hS, hyt'] at e₁
      obtain ⟨x₂, hx₂, e₂⟩ := h1 (s + 1) (vecB W T b yt) (frame_vecB_mem W T i b hb yt)
      have hKa : ((PD.p : ℕ) : O) ^ K = ((PD.p : ℕ) : O) ^ (K - a) * ((PD.p : ℕ) : O) ^ a := by
        rw [← pow_add, Nat.sub_add_cancel haK]
      have E : ((PD.p : ℕ) : O) ^ (K - a) • (W.π₀ ^ (s + 1) • x₀) +
          ((u₁ W ^ (s + 1) - 1) • (W.π₀ ^ (s + 1) • vecB W T b yt) + W.π₀ ^ (s + 1 + 1) • x₂) =
          W.π₀ ^ (s + 1 + 1) • x₁ := by
        rw [← e₁, ← e₀, ← e₂, map_add, LinearMap.map_smul (W.γ T) (((PD.p : ℕ) : O) ^ (K - a)) S₀, hKa,
          mul_smul, smul_sub, smul_sub]
        abel
      have heq : (u₁ W ^ (s + 1) - 1) • vecB W T b yt + ((PD.p : ℕ) : O) ^ (K - a) • x₀ =
          W.π₀ • (x₁ - x₂) := by
        refine sub_eq_zero.1 (frame_π₀_inj W T hw (s + 1) _ ?_)
        rw [smul_sub, smul_add, smul_comm (W.π₀ ^ (s + 1)) (u₁ W ^ (s + 1) - 1),
          smul_comm (W.π₀ ^ (s + 1)) (((PD.p : ℕ) : O) ^ (K - a)), smul_smul (W.π₀ ^ (s + 1)) W.π₀,
          ← pow_succ, smul_sub, ← E]
        abel
      obtain ⟨e, he⟩ := frame_red W T i hw hπΔ b hb yt _ _ x₀ (x₁ - x₂) hx₀
        ⟨(W.NΔ T).sub_mem hx₁.1 hx₂.1, (W.Nl T i).sub_mem hx₁.2 hx₂.2⟩ heq
      have h3 := congrArg (algebraMap O LL) (he m₀)
      rw [map_add, map_mul, map_mul, hyt m₀, map_pow, map_natCast, map_zero] at h3
      set U := algebraMap O LL (u₁ W ^ (s + 1) - 1) with hU
      have h4 : (PD.p : LL) ^ a * U * c (s + 1) m₀ = -algebraMap O LL (e m₀) := by
        have h5 : (PD.p : LL) ^ (K - a) *
            ((PD.p : LL) ^ a * U * c (s + 1) m₀ + algebraMap O LL (e m₀)) = 0 := by
          have h6 : (PD.p : LL) ^ K = (PD.p : LL) ^ (K - a) * (PD.p : LL) ^ a := by
            rw [← pow_add, Nat.sub_add_cancel haK]
          rw [h6] at h3
          linear_combination h3
        rcases mul_eq_zero.1 h5 with h7 | h7
        · exact absurd h7 (pow_ne_zero _ hp0)
        · exact eq_neg_of_add_eq_zero_left h7
      have h8 : v ((PD.p : LL) ^ Formalism.RepresentationBoundsCohomology.N2.aH PD.p (s + 1) * c (s + 1) m₀) =
          v ((PD.p : LL) ^ a * U * c (s + 1) m₀) := by
        rw [frame_aH_succ, pow_add, v.map_mul, v.map_mul, v.map_mul, v.map_mul, hU,
          h2 (s + 1) (Nat.succ_le_succ (Nat.zero_le _)),
          v.map_pow (PD.p : LL) (1 + padicValNat PD.p (s + 1)), W.v_l, nsmul_one]
      rw [h8, h4, v.map_neg]
      exact hO1 _
end Formalism.MainNotions.LiftingTheory
