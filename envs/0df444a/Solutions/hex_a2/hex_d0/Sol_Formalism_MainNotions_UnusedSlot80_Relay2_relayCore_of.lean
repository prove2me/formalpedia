-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.relayCore_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:24:46.041726+00:00
-- url     : https://prove2.me/submissions/388001c3-b52e-4f68-b29a-f2833fdbff95

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Theorems.hex_5c.hex_91.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2__pow_smul_3413c69221d1
import Theorems.hex_4f.hex_df.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_add_26f296f5cf97
import Theorems.hex_8b.hex_ab.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_of_ed612b93d57c
import Theorems.hex_ab.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_gen
import Theorems.hex_1f.hex_63.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_phi
import Theorems.hex_8c.hex_1e.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_smul
import Theorems.hex_e1.hex_45.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_letter
import Theorems.hex_0c.hex_a3.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_Pp___d84af73789ac
import Theorems.hex_0d.hex_77.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_mapA_smul
import Theorems.hex_1f.hex_0f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_map__pow_c5b715685b4b
import Theorems.hex_7e.hex_f9.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_map_6412686cd07c
import Theorems.hex_8d.hex_2f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_add
import Theorems.hex_ad.hex_9d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_mem_Pp_of_inMultiple
import Theorems.hex_42.hex_00.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_map
import Theorems.hex_e2.hex_13.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_pk_mem_A__9995562bc057
import Theorems.hex_3e.hex_17.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_satP_JJ
import Theorems.hex_27.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lA_mem
import Theorems.hex_f7.hex_1e.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_good_add
import Theorems.hex_ff.hex_5d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_good_cong
import Theorems.hex_19.hex_0a.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_good_map
import Theorems.hex_47.hex_19.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_good_self
import Theorems.hex_b1.hex_2b.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_arith_M
import Theorems.hex_32.hex_65.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_solData
import Theorems.hex_8a.hex_12.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_good_of_isTr
import Theorems.hex_a4.hex_31.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_tau_exists
import Theorems.hex_d1.hex_34.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_InFNc_zero
import Theorems.hex_f4.hex_fe.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_InFNc_of_FP
import Theorems.hex_85.hex_99.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_gamma_clause
import Theorems.hex_b7.hex_30.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_arith_h
import Theorems.hex_8e.hex_94.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_jumpsLe_of_win
import Theorems.hex_0e.hex_07.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_cls_unique
import Theorems.hex_1f.hex_03.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_Ps_le_A__2a092b41061a
import Theorems.hex_9d.hex_19.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2___Ps_1c23e3604ce8
import Theorems.hex_38.hex_e8.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_prodPs_mem
import Theorems.hex_ca.hex_74.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_y_letter
import Theorems.hex_2f.hex_27.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_y___fe02a317d3cf
import Theorems.hex_02.hex_34.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_ctx_of
import Theorems.hex_99.hex_81.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_mkTr
import Theorems.hex_dc.hex_05.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Z_of_InI
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_00.hex_89.Thm_Formalism_MainNotions_LiftingTheory_frame_p9A
import Theorems.hex_06.hex_26.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_prodPs_mem
import Theorems.hex_aa.hex_63.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_relay_first
import Theorems.hex_e0.hex_21.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_pow_mem_A__f49f42c0b392


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.Relay2
theorem _root_.solution [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (hH : Formalism.MainNotions.LiftingTheory.coreH W) (hTr : Formalism.MainNotions.LiftingTheory.coreTr W)
    (hSAT : Formalism.MainNotions.ArcLiftingSetup.SATcore W) (hSP : Formalism.MainNotions.ArcLiftingSetup.SATPcore W) (hF1 : Formalism.MainNotions.ArcLiftingSetup.FirstWachFiltration W)
    (hF2 : Formalism.MainNotions.ArcLiftingSetup.SecondWachFiltration W) : Formalism.MainNotions.ArcLiftingSetup.RelayCore W := by
  intro hA hp5 A hAok c hc
  have hs : W.s = 1 := hA.2.1
  have hp2 : PD.p ≠ 2 := hA.2.2
  have hl : 2 ≤ PD.p := PD.hp.two_le
  have hj : 1 ≤ A.j := hAok.2.1
  have hM : 2 * A.G₀ ≤ (PD.p - 1) * A.M PD.p := arith_M PD.p A.G₀ A.h hl hAok.2.2.2.2.2.1
  have hlt : A.h < (PD.p - 1) * A.M PD.p := arith_h PD.p A.h hl
  have hF := hF1 hA A.h (A.M PD.p) hlt
  set j := A.j
  set M := A.M PD.p
  set σ := A.σ PD.p
  refine ⟨fun T hT => ?_, ?_⟩
  · have hTc : IsCrys PD T.ρ := hT.1
    have hJ := jumpsLe_of_win W A hAok T hT
    obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hF.1 T hTc hJ
    have hring := (Formalism.MainNotions.LiftingTheory.frame_p9A W h9 hA T hTc).1
    have hC := ctx_of W hinj hO2 h9 hH hTr hA T hTc
    have hfirst := PhiPowers.relay_first W hs hring h5 A hAok c hc T hT
    have hq : Formalism.MainNotions.ArcLiftingSetup.qA W ∈ W.AΔ := W.AΔ.add_mem hC.hπ (W.AΔ.natCast_mem _)
    have hTP : ∀ {w τ}, Formalism.MainNotions.ArcLiftingSetup.IsTr W A T c w τ → τ ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c j := fun h =>
      mem_Pp_of_inMultiple W T c j hC.hπ (good_of_isTr W T hinj hC.hπ A c h).1
    have exTau : ∀ w, Formalism.MainNotions.ArcLiftingSetup.InI W T c w → ∃ τ, Formalism.MainNotions.ArcLiftingSetup.IsTr W A T c w τ := by
      intro w hw
      obtain ⟨d, b, cf, hb, hsol, hc0, hbd⟩ :=
        solData W T c (Formalism.MainNotions.LiftingTheory.frame_p9A W h9 hA T hTc).2 (hH hA T hTc c).2.2.1 _ (Z_of_InI W T c hw)
      exact tau_exists W T hC hring hp2 A hj hM c w b cf hb hsol hc0 hbd (hH hA T hTc c).2.2.2.1
    have clB : ∀ w τ τ', Formalism.MainNotions.ArcLiftingSetup.IsTr W A T c w τ → Formalism.MainNotions.ArcLiftingSetup.IsTr W A T c w τ' →
        Formalism.MainNotions.ArcLiftingSetup.InFP W T c j (Formalism.MainNotions.LiftingTheory.JJ W j (2 * A.G₀) M) (τ - τ') := by
      intro w τ τ' h h'
      obtain ⟨N, hN⟩ := good_cong W T hC c j _ M σ hM (good_of_isTr W T hinj hC.hπ A c h).2
        (good_of_isTr W T hinj hC.hπ A c h').2
      exact satP_JJ W hSP hA hC.hπ T hTc c j _ M _ ((Formalism.MainNotions.ArcLiftingSetup.Pp W T c j).sub_mem (hTP h) (hTP h')) N hN
    have clC : ∀ w τ, Formalism.MainNotions.ArcLiftingSetup.InI W T c w → Formalism.MainNotions.ArcLiftingSetup.IsTr W A T c w τ →
        Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c + (j : ZMod n)) (W.π₀ ^ M)
          (W.γ T (Formalism.MainNotions.ArcLiftingSetup.lA W ^ σ • ((W.φD T) ^ j) w - τ) -
            (Formalism.MainNotions.ArcLiftingSetup.lA W ^ σ • ((W.φD T) ^ j) w - τ)) := fun w τ hw h =>
      gamma_clause W T hC hSAT hA hTc A c hM hfirst hw (hTP h) (good_of_isTr W T hinj hC.hπ A c h).2
    refine ⟨hfirst, fun w hw => ⟨exTau w hw, fun τ τ' h h' => clB w τ τ' h h',
      fun τ h => clC w τ hw h, ?_, ?_, ?_, ?_⟩, ?_⟩
    ·
      obtain ⟨τ, h⟩ := exTau w hw
      obtain ⟨x, hx⟩ := hc3 (c + (j : ZMod n)) _ (y_letter W T c j σ hw.1 (hTP h))
        (y_Δ W T c j σ hw.2.1 (hTP h)) (clC w τ hw h)
      exact ⟨x, τ, h, hx⟩
    ·
      rintro x x' ⟨τ₁, h₁, hx⟩ ⟨τ₂, h₂, hx'⟩
      have hd := clB w τ₂ τ₁ h₂ h₁
      have hdP : τ₂ - τ₁ ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c j := (Formalism.MainNotions.ArcLiftingSetup.Pp W T c j).sub_mem (hTP h₂) (hTP h₁)
      have h0 := hc5 (c + (j : ZMod n)) (τ₂ - τ₁) (Pp_letter W T c j _ hdP) (Pp_Δ W T c j _ hdP)
        (InFNc_of_FP W T A c hfirst hd)
      have hsum := hc4 (c + (j : ZMod n)) _ _ x' 0 (y_letter W T c j σ hw.1 (hTP h₂))
        (Pp_letter W T c j _ hdP) hx' h0
      rw [show Formalism.MainNotions.ArcLiftingSetup.lA W ^ σ • ((W.φD T) ^ j) w - τ₂ + (τ₂ - τ₁) =
        Formalism.MainNotions.ArcLiftingSetup.lA W ^ σ • ((W.φD T) ^ j) w - τ₁ by abel, add_zero] at hsum
      exact cls_unique W T M hq hc1 hc2 hx hsum
    ·
      intro hw0
      obtain ⟨u0, hu0, hu0c, hwu⟩ := hw0
      obtain ⟨u, hu, -, -, -, hu1⟩ := hC.Tr2 j 1
      have hτ : Formalism.MainNotions.ArcLiftingSetup.InFP W T c j W.π₀ (Formalism.MainNotions.ArcLiftingSetup.lA W ^ σ • ((W.φD T) ^ j) w) := by
        refine ⟨(Formalism.MainNotions.ArcLiftingSetup.lA W ^ σ * u *
            ∏ k ∈ Finset.range j, Formalism.MainNotions.LiftingTheory.pk W k ^ ((PD.p - 1) * 1)) • ((W.φD T) ^ j) u0,
          Pp_gen W T c j ?_ (InNΔi_of W T c hu0 hu0c), ?_⟩
        · exact W.AΔ.mul_mem (W.AΔ.mul_mem (W.AΔ.pow_mem (lA_mem W) _) hu)
            (W.AΔ.prod_mem fun k _ => W.AΔ.pow_mem (pk_mem_AΔ W hC.hπ k) _)
        · rw [hwu, φpow_smul, smul_smul, smul_smul, ← pow_one ((W.φA ^ j) W.π₀), hu1]
          congr 1; ring
      have hG := good_self W T c j (2 * A.G₀) M σ ⟨u0, InNΔi_of W T c hu0 hu0c, hwu⟩
      refine ⟨_, mkTr W hinj hO2 h9 hH hTr hA T hTc A hM c (Z_of_InI W T c hw) hτ hG, ?_⟩
      rw [sub_self]
      exact hc5 (c + (j : ZMod n)) 0 (smul_zero _) (fun δ _ => map_zero _)
        (InFNc_zero W T (c + (j : ZMod n)) (W.π₀ ^ M))
    ·
      rintro Λ' x hΛ' ⟨n', hn', hn'c, hΛw⟩ ⟨τ, h, hx⟩
      have hφΛ : (W.φA ^ j) Λ' ∈ W.AΔ := PhiPowers.φA_pow_mem_AΔ W (Ps_le_AΔ W hC.hπ hΛ') j
      refine hF2 hA A.h M hlt T hTc hJ (c + (j : ZMod n)) _ x
        ((∏ s ∈ Finset.range j, Formalism.MainNotions.ArcLiftingSetup.ps W s ^ A.G₀) * (W.φA ^ j) Λ')
        (Submonoid.mul_mem _ (prodPs_mem W j A.G₀) (φ_Ps W j hΛ'))
        (y_letter W T c j σ hw.1 (hTP h)) ?_ hx
      have hmem : Formalism.MainNotions.ArcLiftingSetup.lA W ^ σ • ((W.φD T) ^ j) n' - (W.φA ^ j) Λ' • τ ∈
          Formalism.MainNotions.ArcLiftingSetup.Pp W T c j :=
        (Formalism.MainNotions.ArcLiftingSetup.Pp W T c j).sub_mem
          (Pp_smul W T c j (W.AΔ.pow_mem (lA_mem W) _) _ (Pp_phi W T c j (InNΔi_of W T c hn' hn'c)))
          (Pp_smul W T c j hφΛ _ (hTP h))
      convert (hfirst _ hmem).2 using 1
      rw [mul_smul, smul_sub, smul_comm ((W.φA ^ j) Λ') (Formalism.MainNotions.ArcLiftingSetup.lA W ^ σ), ← φpow_smul, hΛw,
        one_smul]
    ·
      rintro w₁ w₂ x₁ x₂ hw₁ hw₂ ⟨τ₁, h₁, hx₁⟩ ⟨τ₂, h₂, hx₂⟩
      have g₁ := good_of_isTr W T hinj hC.hπ A c h₁
      have g₂ := good_of_isTr W T hinj hC.hπ A c h₂
      obtain ⟨z₁, hz₁, e₁⟩ := Z_of_InI W T c hw₁
      obtain ⟨z₂, hz₂, e₂⟩ := Z_of_InI W T c hw₂
      have hZ : ∃ z', Formalism.MainNotions.LiftingTheory.InNΔi W T c z' ∧ W.γ T (w₁ + w₂) - (w₁ + w₂) = W.π₀ • z' :=
        ⟨z₁ + z₂, InNΔi_add W T c hz₁ hz₂, by rw [map_add, smul_add, ← e₁, ← e₂]; abel⟩
      refine ⟨τ₁ + τ₂, mkTr W hinj hO2 h9 hH hTr hA T hTc A hM c hZ
        (inMultiple_add W T c j _ g₁.1 g₂.1) (good_add W T c j _ M σ g₁.2 g₂.2), ?_⟩
      have := hc4 (c + (j : ZMod n)) _ _ x₁ x₂ (y_letter W T c j σ hw₁.1 (hTP h₁))
        (y_letter W T c j σ hw₂.1 (hTP h₂)) hx₁ hx₂
      convert this using 2
      rw [map_add, smul_add]; abel
  ·
    rintro T T' f hT hT' w x hw ⟨τ, h, hx⟩
    have hTc : IsCrys PD T.ρ := hT.1
    have hT'c : IsCrys PD T'.ρ := hT'.1
    have hC := ctx_of W hinj hO2 h9 hH hTr hA T hTc
    have g := good_of_isTr W T hinj hC.hπ A c h
    obtain ⟨z, hz, e⟩ := Z_of_InI W T c hw
    have hZ : ∃ z', Formalism.MainNotions.LiftingTheory.InNΔi W T' c z' ∧ W.γ T' (W.map f w) - W.map f w = W.π₀ • z' :=
      ⟨W.map f z, InNΔi_map W f hTc hT'c c hz, by
        rw [← mapA_smul, ← e, map_sub]
        congr 1
        exact (W.map_γ f W.gam w).symm⟩
    refine ⟨W.map f τ, mkTr W hinj hO2 h9 hH hTr hA T' hT'c A hM c hZ (inMultiple_map W f hTc hT'c c j _ g.1)
      (good_map W f hTc hT'c c j _ M σ g.2), ?_⟩
    have hP : τ ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c j := mem_Pp_of_inMultiple W T c j hC.hπ g.1
    have := (hF.2 T T' f hTc hT'c (jumpsLe_of_win W A hAok T hT) (jumpsLe_of_win W A hAok T' hT')
      (c + (j : ZMod n)) _ x (y_letter W T c j σ hw.1 hP) hx)
    convert this using 2
    rw [map_sub, mapA_smul, map_φpow]
end Formalism.MainNotions.UnusedSlot80.Relay2
