-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevR.transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:14:53.413435+00:00
-- url     : https://prove2.me/submissions/933d29ed-1be9-4c78-8c45-eb514ae031a0

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Theorems.hex_aa.hex_02.Thm_Formalism_MainNotions_UnusedSlot80_LevR_finsum_mem_sub
import Theorems.hex_25.hex_fd.Thm_Formalism_MainNotions_UnusedSlot80_LevR_smul_finsum_mem
import Theorems.hex_70.hex_e1.Thm_Formalism_MainNotions_UnusedSlot80_LevR_smul_finsum_sub_mem
import Theorems.hex_e2.hex_39.Thm_Formalism_MainNotions_UnusedSlot80_LevR_supp_fin
import Theorems.hex_84.hex_b2.Thm_Formalism_MainNotions_UnusedSlot80_LevR_laurent_mem
import Theorems.hex_37.hex_95.Thm_Formalism_MainNotions_UnusedSlot80_LevR_laurent_div
import Theorems.hex_3a.hex_08.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevR__V_inj_57facd921fe2
import Theorems.hex_fe.hex_3e.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevR_mem_of_map__V_6a02f97ad8fd
import Theorems.hex_a3.hex_f0.Thm_Formalism_MainNotions_UnusedSlot80_LevR_filLev_eq
import Theorems.hex_1e.hex_d4.Thm_Formalism_MainNotions_UnusedSlot80_LevR_phi_anti
import Theorems.hex_4a.hex_a4.Thm_Formalism_MainNotions_UnusedSlot80_LevR_filLev_anti
import Theorems.hex_92.hex_46.Thm_Formalism_MainNotions_UnusedSlot80_LevR_phi_succ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_add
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    (levB : ∀ T : LocLat G Qp LL O, ZMod n → LL → ↥(W.N T) →+ (ℤ → T.V ⊗[Qp] B))
namespace Formalism.MainNotions.UnusedSlot80.LevR
theorem _root_.solution
    (hEq : ∀ (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL) (x : ↥(W.N T)) (k : ℤ),
      W.levN T i ζ x k = ιV PD (LL := LL) (V := T.V) (levB T i ζ x k))
    (hφ : LevBφ W levB) (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (c : ZMod n) (s : ℕ) (ζ : LL)
    (hζ : ∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j))
    (hQ : PowerSeries.constantCoeff (W.lev c ζ W.Q) ≠ 0) (hp : (PD.p : LL) ≠ 0)
    (ih1 : Lv1 W T (c - 1) s (ζ ^ PD.p)) (ih2 : Lv2 W T (c - 1) s (ζ ^ PD.p)) :
    Lv1 W T c (s + 1) ζ ∧ Lv2 W T c (s + 1) ζ := by
  set c' : ZMod n := c - ((s + 1 : ℕ) : ZMod n) with hc'
  have hcc : c - 1 - (s : ZMod n) = c' := by rw [hc']; push_cast; ring
  have hB1 : ∀ (y : ↥(W.N T)) (k : ℤ), levB T (c - 1) (ζ ^ PD.p) y k ∈ Phi W T s (-k) c' := by
    intro y k
    have h := ih1 y k
    rw [filLev_eq, hEq, hcc] at h
    exact mem_of_map_ιV h
  have hX : ∀ (y : ↥(W.N T)) (m : ℕ) (hx : W.Q ^ m • W.φD T (y : W.DD T) ∈ W.N T) (k : ℤ),
      levB T c ζ ⟨_, hx⟩ k ∈ Phi W T (s + 1) (-k) c' := by
    intro y m hx k
    rw [hφ T hT c ζ hζ y m hx k]
    refine finsum_mem_sub _ fun j => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    exact phi_anti W T (s + 1) c' (by omega : -k ≤ -(k - (j : ℤ))) (phi_succ W T s _ c' (hB1 y _))
  set F : ℤ → Submodule LL (T.V ⊗[Qp] BdR) := fun k => Formalism.MainNotions.WachCoordinates.FilLev W T c (s + 1) (-k) with hF
  have hFm : Monotone F := fun a b hab => filLev_anti W T c (s + 1) (by omega : -b ≤ -a)
  let Good : ↥(W.N T) → Prop := fun x => ∀ k, W.levN T c ζ x k ∈ F k
  have gX : ∀ (y : ↥(W.N T)) (m : ℕ) (hx : W.Q ^ m • W.φD T (y : W.DD T) ∈ W.N T),
      Good ⟨_, hx⟩ := fun y m hx k => by
    show W.levN T c ζ _ k ∈ Formalism.MainNotions.WachCoordinates.FilLev W T c (s + 1) (-k)
    rw [hEq, filLev_eq]
    exact Submodule.mem_map_of_mem (hX y m hx k)
  have gS : ∀ (a : LetA O n) (x : ↥(W.N T)), Good x → Good (a • x) := fun a x hx k => by
    show W.levN T c ζ (a • x) k ∈ F k
    rw [W.levN_smul]
    exact laurent_mem F hFm hx _ k
  have gA : ∀ x y : ↥(W.N T), Good x → Good y → Good (x + y) := fun x y hx hy k => by
    show W.levN T c ζ (x + y) k ∈ F k
    rw [map_add, Pi.add_apply]
    exact (F k).add_mem (hx k) (hy k)
  have g0 : Good 0 := fun k => by
    show W.levN T c ζ 0 k ∈ F k
    rw [map_zero, Pi.zero_apply]
    exact (F k).zero_mem
  have gD : ∀ (a : LetA O n) (x : ↥(W.N T)), PowerSeries.constantCoeff (W.lev c ζ a) ≠ 0 →
      Good (a • x) → Good x := by
    intro a x ha hx
    obtain ⟨m, hm⟩ := W.levN_supp T c ζ x
    exact laurent_div F hFm hm (W.lev c ζ a) ha (fun k => by
      have := hx k
      rwa [W.levN_smul] at this)
  let GoodD : W.DD T → Prop := fun z => ∃ h : z ∈ W.N T, Good ⟨z, h⟩
  have dS : ∀ (a : LetA O n) (z : W.DD T), GoodD z → GoodD (a • z) := fun a z ⟨h, hz⟩ =>
    ⟨(W.N T).smul_mem a h, gS a ⟨z, h⟩ hz⟩
  have dA : ∀ z1 z2 : W.DD T, GoodD z1 → GoodD z2 → GoodD (z1 + z2) :=
    fun z1 z2 ⟨h1, g1⟩ ⟨h2, g2⟩ => ⟨(W.N T).add_mem h1 h2, gA _ _ g1 g2⟩
  have hspan : ∀ z ∈ Submodule.span (LetA O n) (W.φD T '' (W.N T : Set (W.DD T))),
      ∃ M : ℕ, GoodD (W.Q ^ M • z) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, hy, rfl⟩ := hz
      obtain ⟨m, hm⟩ := W.N_φ T y hy
      exact ⟨m, hm, gX ⟨y, hy⟩ m hm⟩
    | zero => exact ⟨0, by rw [smul_zero]; exact ⟨(W.N T).zero_mem, g0⟩⟩
    | add z1 z2 _ _ h1 h2 =>
      obtain ⟨M1, g1⟩ := h1
      obtain ⟨M2, g2⟩ := h2
      refine ⟨M1 + M2, ?_⟩
      have e : W.Q ^ (M1 + M2) • (z1 + z2) =
          W.Q ^ M2 • (W.Q ^ M1 • z1) + W.Q ^ M1 • (W.Q ^ M2 • z2) := by
        rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm M2 M1]
      rw [e]
      exact dA _ _ (dS _ _ g1) (dS _ _ g2)
    | smul a z _ h =>
      obtain ⟨M, g⟩ := h
      exact ⟨M, by rw [smul_comm]; exact dS a _ g⟩
  have L1 : Lv1 W T c (s + 1) ζ := by
    intro x k
    obtain ⟨K', hK'⟩ := W.N_φinv T x x.2
    obtain ⟨M, hM, gM⟩ := hspan _ hK'
    have hxeq : (⟨_, hM⟩ : ↥(W.N T)) = W.Q ^ (M + K') • x :=
      Subtype.ext (by rw [Submodule.coe_smul, pow_add, mul_smul]; rfl)
    rw [hxeq] at gM
    exact gD _ x (by rw [map_pow, map_pow]; exact pow_ne_zero _ hQ) gM k
  refine ⟨L1, fun k w hw => ?_⟩
  rw [filLev_eq] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  obtain ⟨b, hb, rfl⟩ := hz
  have hw' : ιV PD (LL := LL) (V := T.V)
      (((φVB PD (LL := LL) (V := T.V) : Module.End LL (T.V ⊗[Qp] B)) ^ s) b) ∈
      Formalism.MainNotions.WachCoordinates.FilLev W T (c - 1) s (-k) := by
    rw [filLev_eq, hcc]
    exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hb)
  obtain ⟨y, a, ha, hj, hk⟩ := ih2 k _ hw'
  have hj' : ∀ j < k, a • levB T (c - 1) (ζ ^ PD.p) y j ∈ Phi W T s (-j + 1) c' := by
    intro j hjk
    have h := hj j hjk
    rw [filLev_eq, hEq, ← map_smul, hcc] at h
    exact mem_of_map_ιV h
  have hk' : a • levB T (c - 1) (ζ ^ PD.p) y k -
      ((φVB PD (LL := LL) (V := T.V) : Module.End LL (T.V ⊗[Qp] B)) ^ s) b ∈ Phi W T s (-k + 1) c' := by
    have h := hk
    rw [filLev_eq, hEq, ← map_smul, ← map_sub, hcc] at h
    exact mem_of_map_ιV h
  obtain ⟨m, hm0φ⟩ := W.N_φ T y y.2
  have hm : W.Q ^ m • W.φD T (y : W.DD T) ∈ W.N T := hm0φ
  have hU : PowerSeries.coeff 0 (W.lev c ζ (W.Q ^ m)) ≠ 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, map_pow]
    exact pow_ne_zero _ hQ
  have hlam : PowerSeries.coeff 0 (W.lev c ζ (W.Q ^ m)) * (PD.p : LL) ^ k ≠ 0 :=
    mul_ne_zero hU (zpow_ne_zero _ hp)
  obtain ⟨m0, hm0⟩ := W.levN_supp T (c - 1) (ζ ^ PD.p) y
  have hm0' : ∀ k' < m0, levB T (c - 1) (ζ ^ PD.p) y k' = 0 := fun k' hk' =>
    ιV_inj (by rw [← hEq, hm0 k' hk', map_zero])
  have hexp := hφ T hT c ζ hζ y m hm
  refine ⟨⟨_, hm⟩, (PowerSeries.coeff 0 (W.lev c ζ (W.Q ^ m)) * (PD.p : LL) ^ k)⁻¹ * a,
    mul_ne_zero (inv_ne_zero hlam) ha, fun j hjk => ?_, ?_⟩
  · rw [hEq, filLev_eq, ← map_smul]
    apply Submodule.mem_map_of_mem
    rw [hexp, mul_smul]
    apply Submodule.smul_mem
    apply smul_finsum_mem
    intro i
    rw [smul_comm a, smul_comm a, ← LinearMap.map_smul]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    exact phi_anti W T (s + 1) c' (by omega : -j + 1 ≤ -(j - (i : ℤ)) + 1)
      (phi_succ W T s _ c' (hj' _ (by omega)))
  · rw [hEq, filLev_eq, ← map_smul, ← map_sub]
    apply Submodule.mem_map_of_mem
    have e : ((PowerSeries.coeff 0 (W.lev c ζ (W.Q ^ m)) * (PD.p : LL) ^ k)⁻¹ * a) •
        levB T c ζ ⟨_, hm⟩ k -
          ((φVB PD (LL := LL) (V := T.V) : Module.End LL (T.V ⊗[Qp] B)) ^ (s + 1)) b =
        (PowerSeries.coeff 0 (W.lev c ζ (W.Q ^ m)) * (PD.p : LL) ^ k)⁻¹ •
          (a • levB T c ζ ⟨_, hm⟩ k - (PowerSeries.coeff 0 (W.lev c ζ (W.Q ^ m)) * (PD.p : LL) ^ k) •
            ((φVB PD (LL := LL) (V := T.V) : Module.End LL (T.V ⊗[Qp] B)) ^ (s + 1)) b) := by
      rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    rw [e]
    apply Submodule.smul_mem
    rw [hexp]
    have hfin : (Function.support fun i : ℕ => PowerSeries.coeff i (W.lev c ζ (W.Q ^ m)) •
        (((PD.p : LL) ^ (k - (i : ℤ))) •
          φVB PD (LL := LL) (V := T.V) (levB T (c - 1) (ζ ^ PD.p) y (k - (i : ℤ))))).Finite :=
      (supp_fin hm0' (fun i : ℕ => PowerSeries.coeff i (W.lev c ζ (W.Q ^ m)) •
        ((PD.p : LL) ^ (k - (i : ℤ))) • (φVB PD (LL := LL) (V := T.V))) k).subset
        (fun i hi => by simpa only [Function.mem_support, LinearMap.smul_apply] using hi)
    refine smul_finsum_sub_mem _ a hfin _ ?_ ?_
    · have e0 : a • (PowerSeries.coeff 0 (W.lev c ζ (W.Q ^ m)) • (((PD.p : LL) ^ (k - ((0 : ℕ) : ℤ))) •
          φVB PD (LL := LL) (V := T.V) (levB T (c - 1) (ζ ^ PD.p) y (k - ((0 : ℕ) : ℤ))))) -
          (PowerSeries.coeff 0 (W.lev c ζ (W.Q ^ m)) * (PD.p : LL) ^ k) •
            ((φVB PD (LL := LL) (V := T.V) : Module.End LL (T.V ⊗[Qp] B)) ^ (s + 1)) b =
          (PowerSeries.coeff 0 (W.lev c ζ (W.Q ^ m)) * (PD.p : LL) ^ k) •
            φVB PD (LL := LL) (V := T.V) (a • levB T (c - 1) (ζ ^ PD.p) y k -
              ((φVB PD (LL := LL) (V := T.V) : Module.End LL (T.V ⊗[Qp] B)) ^ s) b) := by
        rw [Nat.cast_zero, sub_zero, map_sub, map_smul, pow_succ', Module.End.mul_apply]
        module
      rw [e0]
      exact Submodule.smul_mem _ _ (phi_succ W T s _ c' hk')
    · intro i hi
      rw [smul_comm a, smul_comm a, ← LinearMap.map_smul]
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
      exact phi_anti W T (s + 1) c' (by omega : -k + 1 ≤ -(k - (i : ℤ)) + 1)
        (phi_succ W T s _ c' (hj' _ (by omega)))
end Formalism.MainNotions.UnusedSlot80.LevR
