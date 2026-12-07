-- Prove2me | solution 1 for GlobalTheory.FullRankOnto.exists_fullRk_smallF_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:49:53.709483+00:00
-- url     : https://prove2.me/submissions/7f9bd83b-4fb0-4e2a-8736-27c5b85e7714

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaStdMaxParab
import Definitions.hex_ea.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankZetaSurjective
import Theorems.hex_a4.hex_1d.Thm_GlobalTheory_FullRankOnto_exists_Y0_mul_parab
import Theorems.hex_36.hex_cf.Thm_GlobalTheory_FullRankOnto_smallF_psi_Y0_mul
import Theorems.hex_3d.hex_11.Thm_GlobalTheory_FullRankOnto_psi_mem_fullRk
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_6c.hex_8d.Thm_GlobalTheory_SplitFlip_apow_ne_zero
import Theorems.hex_5e.hex_e4.Thm_GlobalTheory_SplitFlip_apow_neg
import Theorems.hex_9b.hex_ed.Thm_GlobalTheory_SplitFlip_smallF_mul_left
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open scoped Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.FullRankOnto
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
local notation "Yo" => GlobalTheory.FullRankCoinv.Y0 k n d
namespace GlobalTheory.FullRankOnto
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (n d : ℕ) (ν : kˣ →* ℂˣ), n ≤ d →
    GlobalTheory.SmGL.IsSmoothChar ν →
    ∀ f ∈ GlobalTheory.FullRankCoinv.indSp k n d ν,
    ∃ Ψ ∈ GlobalTheory.FullRankCoinv.fullRk k n d, ∀ h : GL (Fin d) k,
      smallF (haarVol (GlobalTheory.SplitWeil.KO k (Fin n))) ν Ψ (GlobalTheory.FullRankCoinv.Y0 k n d * h.val) = f h := by
  intro k _ _ _ _ _ _ n d ν hnd _ f hf
  refine ⟨psi f, psi_mem_fullRk hnd hf, fun h => ?_⟩
  obtain ⟨p, hp, κ₀, h₀, rfl⟩ := (GlobalTheory.MaxParabIwasawa.iwasawa_stdMaxParab k d (d - n) n
    (Nat.sub_add_cancel hnd) h).2
  obtain ⟨D, hD⟩ := exists_Y0_mul_parab hnd hp
  have e : GlobalTheory.FullRankCoinv.Y0 k n d * (p * κ₀).val = D.val * (GlobalTheory.FullRankCoinv.Y0 k n d * κ₀.val) := by
    rw [Units.val_mul, ← Matrix.mul_assoc, hD, Matrix.mul_assoc]
  have h1 := smallF_mul_left (haarVol (KO k (Fin n))) ν (psi f) D (GlobalTheory.FullRankCoinv.Y0 k n d * κ₀.val)
  rw [smallF_psi_Y0_mul hnd hf h₀] at h1
  rw [e, hf.2 p κ₀ D hD, ← h1, Units.val_inv_eq_inv_val, Fintype.card_fin, neg_div, apow_neg]
  have h2 : (ν (gdet D) : ℂ) ≠ 0 := Units.ne_zero _
  have h3 := apow_ne_zero (gdet D) ((d : ℂ) / 2)
  field_simp
end GlobalTheory.FullRankOnto
