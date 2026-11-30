-- Prove2me | solution 1 for Auto.calderon_transference_external
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:25:06.743015+00:00
-- url     : https://prove2.me/submissions/5327d2ff-3c7d-48c0-8013-6e7d07592bcf

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_76.hex_58.Thm_Auto_ct_endpointEnergy_eq
public import Theorems.hex_83.hex_6a.Thm_Auto_ct_energy_eq
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
public import Theorems.hex_06.hex_47.Thm_Auto_ct_calderon_transference_external
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → ℝ≥0∞) (hp : ∀ i, 1 < p i ∧ p i < ∞)
    (hsum : (∑ i, ((p i)⁻¹).toReal) = 1 / 2) (C : ℝ) (hC : 0 < C) :
    0 < C_calderon_transference_external n ∧ ∀ g : ℕ → ℝ,
      (∀ J, 0 < J → 1 ≤ g J) →
      aux_realVariableJumpBound p C g →
        aux_realErgodicJumpBound.{u} p
          (C_calderon_transference_external n * C) g := by
  obtain ⟨hK, htransfer⟩ :=
    Auto.ct_calderon_transference_external.{u}
      hn p hp hsum C hC
  refine ⟨?_, ?_⟩
  · simpa [C_calderon_transference_external] using hK
  intro g hg hreal
  have hctreal : Auto.realVariableJumpBound p C g := by
    intro J hJ t ht htpos f hf
    rw [ct_endpointEnergy_eq t htpos f]
    exact hreal J hJ t ht htpos f hf
  have hct := htransfer g hg hctreal
  intro X _ μ S J hJ N hN hNpos f hf
  have h := hct X μ (ctSystem S) J hJ N hN hNpos f hf
  rw [ct_energy_eq S N f] at h
  exact h
end Auto
