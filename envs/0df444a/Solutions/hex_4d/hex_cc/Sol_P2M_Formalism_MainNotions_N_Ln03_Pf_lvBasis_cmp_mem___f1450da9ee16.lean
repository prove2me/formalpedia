-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis_cmp_mem___f1450da9ee16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:32:49.295173+00:00
-- url     : https://prove2.me/submissions/52f0173a-41bc-4931-ba89-60483abbc414

import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Definitions.hex_a2.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisPhi
import Definitions.hex_02.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisCmp
import Theorems.hex_75.hex_8b.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_cmp_congr
import Theorems.hex_12.hex_dc.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_cmp_add
import Theorems.hex_83.hex_a7.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_letE_idem
import Theorems.hex_8a.hex_6a.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_cmp_smul_letter
import Theorems.hex_73.hex_ad.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_cmp_Qpow
import Theorems.hex_7c.hex_fb.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_p_ne_zero
import Theorems.hex_a8.hex_a4.Thm_Formalism_ExponentWindows_E_Prim_QQ_map
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_add
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (h3 : ∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T),
      W.cmp T ⟨_, hk⟩ = ((PD.p : LL) ^ k) • φVB PD (LL := LL) (V := T.V) (W.cmp T x))
    (j : ZMod n) {y : W.DD T} (hy : y ∈ W.N T) (hyj : (letE j : LetA O n) • y = y) :
    W.cmp T ⟨y, hy⟩ ∈ (Dcris PD T.ρ).map (φVB PD (LL := LL) (V := T.V)) := by
  set U := (Dcris PD T.ρ).map (φVB PD (LL := LL) (V := T.V)) with hU
  have key : ∀ z ∈ Submodule.span (LetA O n) (W.φD T '' (W.N T : Set (W.DD T))),
      ∃ m : ℕ, ∀ i, ∃ h : (letE i : LetA O n) • W.Q ^ m • z ∈ W.N T, W.cmp T ⟨_, h⟩ ∈ U := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨k, hk⟩ := W.N_φ T x hx
      have hk2 : W.Q ^ k • W.φD T x ∈ W.N T := hk
      refine ⟨k, fun i => ⟨(W.N T).smul_mem _ hk2, ?_⟩⟩
      have hx' : (letE (i - 1) : LetA O n) • x ∈ W.N T := (W.N T).smul_mem _ hx
      have he : (letE i : LetA O n) • W.Q ^ k • W.φD T x =
          W.Q ^ k • W.φD T ((letE (i - 1) : LetA O n) • x) := by
        rw [φD_smulA W, φA_letE W, smul_comm]
      have hk' : W.Q ^ k • W.φD T ((letE (i - 1) : LetA O n) • x) ∈ W.N T := he ▸ (W.N T).smul_mem _ hk2
      rw [lvBasis_cmp_congr _ hk' he]
      rw [h3 ⟨_, hx'⟩ k hk']
      exact U.smul_mem _ (Submodule.mem_map_of_mem (W.cmp_mem T _))
    | zero =>
      refine ⟨0, fun i => ⟨by simp, ?_⟩⟩
      rw [lvBasis_cmp_congr _ (W.N T).zero_mem (by simp)]
      have h0 : W.cmp T ⟨0, (W.N T).zero_mem⟩ = 0 := map_zero (W.cmp T)
      rw [h0]
      exact U.zero_mem
    | add z₁ z₂ _ _ h₁ h₂ =>
      obtain ⟨m₁, hm₁⟩ := h₁
      obtain ⟨m₂, hm₂⟩ := h₂
      refine ⟨m₁ + m₂, fun i => ?_⟩
      obtain ⟨ha, hca⟩ := hm₁ i
      obtain ⟨hb, hcb⟩ := hm₂ i
      have ha' := (W.N T).smul_mem (W.Q ^ m₂) ha
      have hb' := (W.N T).smul_mem (W.Q ^ m₁) hb
      have he : (letE i : LetA O n) • W.Q ^ (m₁ + m₂) • (z₁ + z₂) =
          W.Q ^ m₂ • (letE i : LetA O n) • W.Q ^ m₁ • z₁ +
            W.Q ^ m₁ • (letE i : LetA O n) • W.Q ^ m₂ • z₂ := by
        simp only [smul_add, smul_smul]
        congr 1 <;> congr 1 <;> ring
      refine ⟨he ▸ (W.N T).add_mem ha' hb', ?_⟩
      rw [lvBasis_cmp_congr _ ((W.N T).add_mem ha' hb') he, lvBasis_cmp_add ha' hb',
        lvBasis_cmp_Qpow ha, lvBasis_cmp_Qpow hb]
      exact U.add_mem (U.smul_mem _ hca) (U.smul_mem _ hcb)
    | smul a z _ hz =>
      obtain ⟨m, hm⟩ := hz
      refine ⟨m, fun i => ?_⟩
      obtain ⟨h, hc⟩ := hm i
      have he : (letE i : LetA O n) • W.Q ^ m • (a • z) = a • (letE i : LetA O n) • W.Q ^ m • z := by
        rw [smul_comm (W.Q ^ m) a z, smul_comm (letE i : LetA O n) a]
      refine ⟨he ▸ (W.N T).smul_mem a h, ?_⟩
      rw [lvBasis_cmp_congr _ ((W.N T).smul_mem a h) he,
        lvBasis_cmp_smul_letter h i (lvBasis_letE_idem i _)]
      exact U.smul_mem _ hc
  obtain ⟨k, hk⟩ := W.N_φinv T y hy
  have hk2 : W.Q ^ k • y ∈ Submodule.span (LetA O n) (W.φD T '' (W.N T : Set (W.DD T))) := hk
  obtain ⟨m, hm⟩ := key _ hk2
  obtain ⟨h, hc⟩ := hm j
  have he : (letE j : LetA O n) • W.Q ^ m • W.Q ^ k • y = W.Q ^ (m + k) • y := by
    rw [smul_comm (letE j : LetA O n), smul_comm (letE j : LetA O n), hyj, pow_add, mul_smul]
  rw [lvBasis_cmp_congr _ ((W.N T).smul_mem _ hy) he, lvBasis_cmp_Qpow hy] at hc
  have hc2 := U.smul_mem (((PD.p : ℕ) : LL) ^ (m + k))⁻¹ hc
  rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (lvBasis_p_ne_zero W)), one_smul] at hc2
end Formalism.MainNotions.N.Ln03.Pf
