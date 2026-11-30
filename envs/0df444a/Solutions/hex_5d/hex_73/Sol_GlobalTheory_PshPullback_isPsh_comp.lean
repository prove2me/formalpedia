-- Prove2me | solution 1 for GlobalTheory.PshPullback.isPsh_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:40:44.146034+00:00
-- url     : https://prove2.me/submissions/f21a7ab7-a025-4cf3-949e-d651a7093c35

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_46.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshLimitIsPshStatement
import Definitions.hex_01.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshCompAnalytic
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_e0.hex_3f.Thm_GlobalTheory_T_psh_limit_is_psh
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_7b.hex_23.Thm_ReciprocityTheory_AnForm_A_isPsh_iff_isLeviPsh_thm
import Theorems.hex_d9.hex_5f.Thm_ReciprocityTheory_AnForm_A_mollifierInhabit_thm
import Theorems.hex_a0.hex_8f.Thm_ReciprocityTheory_AnForm_A_mollify_thm
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open GlobalTheory GlobalTheory.PshPullback
open Metric Filter Topology ReciprocityTheory.AnForm.A
open scoped ContDiff
namespace GlobalTheory.PshPullback
theorem _root_.solution : ∀ (D D' : ℕ) (U : Set (Fin D → ℂ)) (V : Set (Fin D' → ℂ))
    (φ : (Fin D → ℂ) → ℝ) (h : (Fin D' → ℂ) → (Fin D → ℂ)), IsOpen U → IsOpen V →
    ReciprocityTheory.AnForm.A.IsPsh U φ → AnalyticOnNhd ℂ h V → Set.MapsTo h V U →
    ReciprocityTheory.AnForm.A.IsPsh V (φ ∘ h) := by
  intro D D' U V φ h hU hV hφ hh hmaps
  obtain ⟨ρ⟩ := mollifierInhabit_thm D
  have hM := mollify_thm D ρ U φ hU hφ
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hcont : ContinuousOn h V := fun x hx => (hh x hx).continuousAt.continuousWithinAt
  refine GlobalTheory.T.psh_limit_is_psh D' V (φ ∘ h) (fun n => molli ρ (ε n) φ ∘ h)
    (fun n => V ∩ h ⁻¹' shrink U (ε n)) hV (hφ.1.comp hcont hmaps) ?_ ?_ ?_
  · intro n
    obtain ⟨hSo, hSc, hSp, -⟩ := hM.1 (ε n) (hεpos n)
    have hVo : IsOpen (V ∩ h ⁻¹' shrink U (ε n)) := hcont.isOpen_inter_preimage hV hSo
    have hC2S : ContDiffOn ℝ 2 (molli ρ (ε n) φ) (shrink U (ε n)) :=
      hSc.of_le (WithTop.coe_le_coe.2 le_top)
    have hLevi := (isPsh_iff_isLeviPsh_thm D _ _ hSo hC2S).1 hSp
    have hat : ∀ x ∈ V ∩ h ⁻¹' shrink U (ε n), ContDiffAt ℝ 2 (molli ρ (ε n) φ) (h x) :=
      fun x hx => hC2S.contDiffAt (hSo.mem_nhds hx.2)
    have hC2 : ContDiffOn ℝ 2 (molli ρ (ε n) φ ∘ h) (V ∩ h ⁻¹' shrink U (ε n)) := by
      intro x hx
      exact ((hat x hx).comp x ((hh x hx.1).restrictScalars.contDiffAt)).contDiffWithinAt
    refine (isPsh_iff_isLeviPsh_thm D' _ _ hVo hC2).2 ⟨hC2, fun x hx w => ?_⟩
    rw [ReciprocityTheory.AnForm.levi_comp w (hh x hx.1) (hat x hx)]
    exact hLevi.2 (h x) hx.2 _
  · intro K hK hKV
    have hhK : IsCompact (h '' K) := hK.image_of_continuousOn (hcont.mono hKV)
    obtain ⟨δ, hδ, hδU⟩ := hhK.exists_cthickening_subset_open hU
      (Set.image_subset_iff.2 fun x hx => hmaps (hKV hx))
    have hCc : IsCompact (cthickening δ (h '' K)) := hhK.cthickening
    obtain ⟨M, hMb⟩ := (hφ.1.mono hδU).bddAbove_of_isCompact hCc
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, M, fun n hn => ?_⟩
    have hεδ : ε n ≤ δ := by
      have hn' : (1 / δ : ℝ) < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      simp only [hε]
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at hn'
      linarith
    have hball : ∀ z ∈ K, closedBall (h z) (ε n) ⊆ cthickening δ (h '' K) := fun z hz =>
      (closedBall_subset_closedBall hεδ).trans
        (closedBall_subset_cthickening (Set.mem_image_of_mem h hz) δ)
    have hsh : ∀ z ∈ K, h z ∈ shrink U (ε n) := fun z hz => (hball z hz).trans hδU
    refine ⟨fun z hz => ⟨hKV hz, hsh z hz⟩, fun z hz => ?_⟩
    obtain ⟨-, -, -, hb⟩ := hM.1 (ε n) (hεpos n)
    refine (hb (h z) (hsh z hz)).2.trans ?_
    refine csSup_le ((nonempty_closedBall.2 (hεpos n).le).image φ) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hMb ⟨y, hball z hz hy, rfl⟩
  · intro z hz
    have h0 : Tendsto ε atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_one_div_add_atTop_nhds_zero_nat) (Eventually.of_forall hεpos)
    exact (hM.2 (h z) (hmaps hz)).comp h0
end GlobalTheory.PshPullback
