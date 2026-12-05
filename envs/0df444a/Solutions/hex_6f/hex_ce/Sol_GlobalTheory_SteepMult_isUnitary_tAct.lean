-- Prove2me | solution 1 for GlobalTheory.SteepMult.isUnitary_tAct
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:25:05.042982+00:00
-- url     : https://prove2.me/submissions/1beac866-e437-4cc5-ad39-6762aabb0fa7

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_c1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitaryTAct
import Theorems.hex_e2.hex_02.Thm_GlobalTheory_SteepMult_formT_apply
import Theorems.hex_1d.hex_be.Thm_GlobalTheory_SteepMult_star_adP_Eab
import Theorems.hex_29.hex_91.Thm_GlobalTheory_SteepMult_sum_update_swap
import Theorems.hex_8f.hex_32.Thm_GlobalTheory_SteepMult_tAct_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult
theorem solution (R S k : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] (actW : Mat R S →ₗ[ℂ] Module.End ℂ W)
    (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (h : IsUnitary actW B) : IsUnitary (tAct k actW) (formT k B) := by
  obtain ⟨hs, hp, ha⟩ := h
  refine ⟨fun Ψ Φ => ?_, fun Ψ hΨ => ?_, fun a b hab Ψ Φ => ?_⟩
  · simp only [formT_apply, star_sum, hs]
  · rw [formT_apply, Complex.re_sum]
    obtain ⟨g, hg⟩ := Function.ne_iff.1 hΨ
    refine Finset.sum_pos' (fun g' _ => ?_) ⟨g, Finset.mem_univ _, hp _ hg⟩
    by_cases h0 : Ψ g' = 0
    · simp [h0]
    · exact (hp _ h0).le
  · simp only [formT_apply, tAct_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib, ha a b hab, map_sum,
      LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, star_adP_Eab, RingHom.id_apply]
    congr 1
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin k → NC R S)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := sum_update_swap i (fun g g' : Fin k → NC R S => adP (Eab b a) (g' i) (g i) * B (Ψ g') (Φ g))
    simpa only [Function.update_self] using this
