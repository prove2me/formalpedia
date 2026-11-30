-- Prove2me | solution 1 for P2M_UpperTheory_Comparison__sigA_le_84a71e82304c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:42:24.628214+00:00
-- url     : https://prove2.me/submissions/29da6222-36e6-4764-89f2-dc380261da8f

import Definitions.hex_71.hex_01.Def_Development_AutomorphicArithmetic_PrimitiveCosets_CoreAtH
import Definitions.hex_fc.hex_b1.Def_Development_AutomorphicArithmetic_PrimitiveCosets_PrimRead
import Definitions.hex_51.hex_3e.Def_Development_AutomorphicArithmetic_PrimitiveCosets_CardPsiA
import Definitions.hex_9a.hex_3d.Def_Development_AutomorphicArithmetic_PrimitiveCosets_SigALe
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_1a.hex_5e.Thm_Formalism_HC_HostRaw_isPrimOf_prim
import Theorems.hex_ab.hex_53.Thm_P2M_UpperTheory_Comparison__card_PsiA_f174cd9d4385
import Theorems.hex_9c.hex_58.Thm_P2M_UpperTheory_Comparison__prim_read_a62b442f7a8d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
open UpperTheory.Comparison₂ Deduction.CH Formalism Formalism.HC Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr
  Formalism.LFunctionChainParameters.LChain Formalism.LFunctionChainParameters.LHost
private theorem character_trivial_first_factor (φ : Frame) (ψ : AddChar (E0 × φ.A) ℂ) (h : ψ ∈ PsiA φ.A0) : Frame.TrivialOnFirstFactor (chr φ ψ) := by
  intro s hs
  apply Units.ext
  simp only [PsiA, Finset.mem_filter, Finset.mem_univ, true_and] at h
  have e : ((chr φ ψ (φ.tau1 s)) : ℂ) = ψ (0, s) := by
    simp [chr, toE, Frame.tau1, Frame.iotaInv, Frame.iota]
    rfl
  rw [e, Units.val_one]
  exact h s hs
private theorem chr_bounded (Λ : Level) (φ : Frame) (H : HostRaw φ) (ψ : AddChar (E0 × φ.A) ℂ) (h : ψ ∈ PsiA φ.A0)
    (hk : ψ ∉ keptA Λ H) : chr φ ψ ∈ H.Bounded Λ.KEPT := by
  have hT := character_trivial_first_factor φ ψ h
  have hsq : chr φ ψ φ.iod * chr φ ψ φ.iod = 1 := by
    rw [← map_mul]
    have e : φ.iod * φ.iod = 1 := by
      simp only [Frame.iod]
      ext <;> simp
    rw [e, map_one]
  have hv : (chr φ ψ φ.iod : ℂ) * (chr φ ψ φ.iod : ℂ) = 1 := by
    rw [← Units.val_mul, hsq, Units.val_one]
  rcases mul_self_eq_one_iff.mp hv with h1 | h1
  · left
    refine ⟨⟨hT, Units.ext (by simpa using h1)⟩, ?_⟩
    intro hK
    apply hk
    simpa [keptA] using hK
  · right
    exact ⟨hT, Units.ext (by simpa using h1)⟩
end

set_option autoImplicit false
open UpperTheory.Comparison₂ Deduction.CH Formalism Formalism.HC Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr
  Formalism.LFunctionChainParameters.LChain Formalism.LFunctionChainParameters.LHost
namespace UpperTheory.Comparison₂
theorem _root_.solution :
    ∀ (Λ : Level) (φ : Frame) (H : HostAx φ) (TT : Finset φ.A) (x eps C : ℝ) (ell : AddChar (E0 × φ.A) ℂ → ℂ), 0 < x →
      EAtH Λ H.toHostRaw TT x eps C → HostAddCharCompatible H.toHostRaw ell →
        SigA (arith H.toHostRaw) ell φ.A0 (keptA Λ H.toHostRaw) x ≤ 4 * (Λ.o : ℝ) * x ^ ((1 : ℝ) / 2 + eps) := by
  intro Λ φ H TT x eps C ell hx hE hell
  classical
  unfold SigA
  have hb : ∀ ψ ∈ PsiA φ.A0 \ keptA Λ H.toHostRaw,
      ‖GPsi (arith H.toHostRaw) ell ψ x‖ ≤ x ^ ((1 : ℝ) / 2 + eps) := by
    intro ψ hψ
    rw [Finset.mem_sdiff] at hψ
    rw [(prim_read φ H ell hell ψ).2 x]
    exact hE.bdG _ (chr_bounded Λ φ H.toHostRaw ψ hψ.1 hψ.2) _ _ (HostRaw.isPrimOf_prim _ _)
  calc _ ≤ ∑ ψ ∈ PsiA φ.A0 \ keptA Λ H.toHostRaw, x ^ ((1 : ℝ) / 2 + eps) := Finset.sum_le_sum hb
    _ = ((PsiA φ.A0 \ keptA Λ H.toHostRaw).card : ℝ) * x ^ ((1 : ℝ) / 2 + eps) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((PsiA φ.A0).card : ℝ) * x ^ ((1 : ℝ) / 2 + eps) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx.le _)
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    _ = 4 * (Λ.o : ℝ) * x ^ ((1 : ℝ) / 2 + eps) := by
        rw [card_PsiA, hE.o_eq]
        push_cast
        ring
end UpperTheory.Comparison₂
