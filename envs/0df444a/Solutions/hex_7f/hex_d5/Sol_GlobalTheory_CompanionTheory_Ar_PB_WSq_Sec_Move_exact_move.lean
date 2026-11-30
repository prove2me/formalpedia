-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move.exact_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:47:34.762225+00:00
-- url     : https://prove2.me/submissions/33eb6c5b-92bb-4e96-a663-37016ad8ce9b

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_17.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetFacChange
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_46.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentFrameComparison
import Theorems.hex_24.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_cc_base
import Theorems.hex_33.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_cc_step
import Theorems.hex_e9.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_val_move
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
theorem _root_.solution {M : FlagModel y Ψ N j} {F₁ F₂ : FrameData ι Ψ N M.Ω M.blk}
    {zb : (Σ k, baseIdx ι M.blk k) → ℂ} (hz : zb ∈ mcPts (mCoordIdeal M.x)) (h1 : ∀ k, zb ⟨k, F₁.c k⟩ ≠ 0)
    (h2 : ∀ k, zb ⟨k, F₂.c k⟩ ≠ 0) (τ : Ψ) (i : Fin N) {S h' : Matrix (Fin N) (Fin N) ℂ} {z : (Σ k, ι k) → ℂ}
    (hd : detFac j i S ≠ 0) (hb : basePart M.blk z = zb)
    (hs : ∀ k, M.blk (τ, i) = some k → ∀ m : ι k, detFac j i S * plk M F₁ zb i ⟨k, m⟩ (S * h') =
      (∏ k', zeta M zb F₁ F₂ k' ^ M.b (τ, i) k') * plk M F₂ zb i ⟨k, m⟩ h')
    (hex : M.ExactAt F₂ (τ, i) z h') :
    M.ExactAt F₁ (τ, i) (fun q => cc M τ (zeta M zb F₁ F₂) S q.1 * z q) (S * h') := by
  have hζ : ∀ k, zeta M zb F₁ F₂ k ≠ 0 := fun k => div_ne_zero (h2 k) (h1 k)
  refine ⟨fun k => ?_, fun k hk m => ?_⟩
  · show cc M τ _ S k.1 * z ⟨k.1, F₁.c k⟩ = 1
    have e1 : z ⟨k.1, F₁.c k⟩ = zb ⟨k, F₁.c k⟩ := congrFun hb ⟨k, F₁.c k⟩
    have e2 : zb ⟨k, F₂.c k⟩ = 1 := by
      rw [← hb]
      exact hex.1 k
    rw [cc_base, e1, zeta, div_mul_cancel₀ _ (h1 k), e2]
  · have e := hex.2 k hk m
    have hv := val_move hz hζ (cc_base M τ (zeta M zb F₁ F₂) S) hb
    show cc M τ _ S k * z ⟨k, m⟩ = _
    simp only [hv]
    rw [hb] at e
    have h3 := hs k hk m
    unfold plk at h3
    rw [cc_step M τ _ S hk, e, mul_assoc, ← h3, inv_mul_cancel_left₀ hd]
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
