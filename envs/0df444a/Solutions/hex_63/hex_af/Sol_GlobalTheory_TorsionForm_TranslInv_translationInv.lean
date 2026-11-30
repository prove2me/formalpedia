-- Prove2me | solution 1 for GlobalTheory.TorsionForm.TranslInv.translationInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:10.941427+00:00
-- url     : https://prove2.me/submissions/e7d6a4fc-92ac-4b20-a716-9c124aaeb0d4

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_a8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslationStatement
import Definitions.hex_8f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnSquarePeriodFunctionStatement
import Definitions.hex_11.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralAddRight
import Theorems.hex_f0.hex_fd.Thm_P2M_GlobalTheory_TorsionForm_TranslInv_per_add__f7f27249e045
import Theorems.hex_00.hex_21.Thm_GlobalTheory_TorsionForm_TranslInv_curv_transl
import Theorems.hex_9e.hex_0a.Thm_P2M_GlobalTheory_TorsionForm_TranslInv_setIntegral_add_right__0e39d49b4c4c
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
import Theorems.hex_49.hex_f0.Thm_P2M_GlobalTheory_TranslNatural_per_add__a3e81ab67d80
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.TranslInv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
open MeasureTheory
namespace GlobalTheory.TorsionForm.TranslInv
theorem _root_.solution : TranslationInv := by
  intro E _ _ _ g n B τ M j h hD x β b hb T hT
  obtain ⟨F, ⟨D, hDf, hK⟩, hMel⟩ := hT
  obtain ⟨hτ, -, -, hh⟩ := hD
  refine ⟨F, ⟨(· + x) ⁻¹' D, ?_, fun u hu => ?_⟩, hMel⟩
  · refine hDf.preimage_of_equiv (measurePreserving_add_right volume x).quasiMeasurePreserving
      Function.bijective_id fun l y => ?_
    simp only [id, vadd_eq_add, Submodule.vadd_def, add_assoc]
  obtain ⟨K, hKh, hF⟩ := hK u hu
  refine ⟨fun t z z' => K t (z + per (τ b) x) (z' + per (τ b) x), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hKh.1.comp (contDiff_fst.prodMk ((contDiff_snd.fst.add contDiff_const).prodMk
      (contDiff_snd.snd.add contDiff_const))).contDiffOn fun a ha => ⟨ha.1, trivial⟩
  · intro t ht l hl z z'
    have e := hKh.2.1 t ht l hl (z + per (τ b) x) (z' + per (τ b) x)
    refine ⟨?_, ?_⟩
    · simp only [translPullFactor, transl]
      rw [add_right_comm z]
      exact e.1
    · simp only [translPullFactor, transl]
      rw [add_right_comm z']
      exact e.2
  · intro t ht z z' w
    have hf : ContDiff ℝ ∞ (fun y => K t y (z' + per (τ b) x) w) := by
      have h1 : ContDiffOn ℝ ∞ (fun y => K t y (z' + per (τ b) x)) univ :=
        hKh.1.comp (f := fun y : Fin g → ℂ => (t, y, z' + per (τ b) x))
          (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn
          fun y _ => ⟨ht, trivial⟩
      exact ((ContinuousLinearMap.apply ℂ (Ext (n + n + g)) w).restrictScalars ℝ).contDiff.comp
        (contDiffOn_univ.1 h1)
    have e := curv_transl hτ hh.1 hh.2.1 β u x hb hf z
    simp only at e ⊢
    rw [e]
    exact hKh.2.2.1 t ht (z + per (τ b) x) (z' + per (τ b) x) w
  · intro f hf
    have hf' : IsSec τ M j b (fun y => f (y - per (τ b) x)) := by
      refine ⟨hf.1.comp (contDiff_id.sub contDiff_const), fun l hl z => ?_⟩
      have e := hf.2 l hl (z - per (τ b) x)
      simp only [translPullFactor, transl, sub_add_cancel] at e
      show f (z + per (τ b) l - per (τ b) x) = j l (b, z) • f (z - per (τ b) x)
      rw [show z + per (τ b) l - per (τ b) x = z - per (τ b) x + per (τ b) l by abel, e]
    have h1 := (hKh.2.2.2 _ hf').comp (· + per (τ b) x) (continuous_id.add continuous_const)
    convert h1 using 1
    · funext t z
      simp only [Function.comp]
      rw [← setIntegral_add_right' D x]
      congr 1
      funext y
      rw [per_add', add_sub_cancel_right]
    · funext z
      simp
  · rw [hF]
    congr 1
    rw [← setIntegral_add_right' D x (fun y => strN (K 1 (per (τ b) y) (per (τ b) y)))]
    simp only [per_add']
end GlobalTheory.TorsionForm.TranslInv
