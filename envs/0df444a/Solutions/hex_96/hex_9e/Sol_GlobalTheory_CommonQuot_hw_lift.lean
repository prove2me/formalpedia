-- Prove2me | solution 1 for GlobalTheory.CommonQuot.hw_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:22:41.780637+00:00
-- url     : https://prove2.me/submissions/f40d410f-2e94-4b2a-af64-5855c7df1955

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Theorems.hex_e8.hex_53.Thm_P2M_GlobalTheory_CommonQuot_mem_hwSub__e03945fbcba9
import Theorems.hex_f7.hex_79.Thm_P2M_GlobalTheory_CommonQuot_isKC_diag__596fc52e3206
import Theorems.hex_4d.hex_72.Thm_P2M_GlobalTheory_CommonQuot_isKC_pos__16ffb3a07d0e
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_94.hex_0b.Thm_GlobalTheory_BlockReps_exists_compl
import Theorems.hex_fb.hex_e9.Thm_GlobalTheory_BlockReps_stable_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
namespace GlobalTheory.CommonQuot
theorem _root_.solution {a : Mat p q →ₗ[ℂ] Module.End ℂ V} {b : Mat p q →ₗ[ℂ] Module.End ℂ V'}
    (hL : IsKLieAct a) (hwts : ∀ v, v ∈ ⨆ μ : Ix p q → ℚ, wtSub a μ)
    (g : V →ₗ[ℂ] V') (hg : ∀ Z v, g (a Z v) = b Z (g v)) {μ : Ix p q → ℚ}
    {W : Submodule ℂ V} [FiniteDimensional ℂ W] (sW : KStable a W) {w : V} (hw : w ∈ W)
    (h : g w ∈ hwSub b μ) : ∃ u ∈ hwSub a μ, g u = g w := by
  have sK : KStable a (W ⊓ LinearMap.ker g) := GlobalTheory.BlockReps.stable_inf sW (fun Z _ y hy => by
    rw [LinearMap.mem_ker] at hy ⊢; rw [hg, hy, map_zero])
  obtain ⟨C, sC, hKC, hKCW⟩ := GlobalTheory.BlockReps.exists_compl hL sW (fun v _ => hwts v)
    (W ⊓ LinearMap.ker g) inf_le_left sK
  have hw' : w ∈ (W ⊓ LinearMap.ker g) ⊔ C := by rw [hKCW]; exact hw
  obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.1 hw'
  have hgc : g c = g (k + c) := by rw [map_add, LinearMap.mem_ker.1 hk.2, zero_add]
  have hCW : C ≤ W := by rw [← hKCW]; exact le_sup_right
  have inj : ∀ x ∈ C, g x = 0 → x = 0 := by
    intro x hx hgx
    have : x ∈ (W ⊓ LinearMap.ker g) ⊓ C := ⟨⟨hCW hx, hgx⟩, hx⟩
    rw [hKC] at this; exact (Submodule.mem_bot ℂ).1 this
  refine ⟨c, ?_, hgc⟩
  rw [← hgc] at h
  rw [mem_hwSub'] at h ⊢
  refine ⟨fun i => inj _ (C.sub_mem (sC _ (isKC_diag' i) c hc) (C.smul_mem _ hc)) ?_,
    fun i j hij => inj _ (sC _ (isKC_pos' hij) c hc) ?_⟩
  · rw [map_sub, map_smul, hg]; exact h.1 i
  · rw [hg]; exact h.2 i j hij
end GlobalTheory.CommonQuot
