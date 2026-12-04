-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc3.ReproPf.fock_reproducing_formula
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:44:26.253482+00:00
-- url     : https://prove2.me/submissions/4f5a36f3-21d3-4002-9eba-f000f52706a5

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_c1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReproducingPolynomialValueAtOneMaxCompact
import Theorems.hex_9c.hex_a2.Thm_GlobalTheory_PsCo_Pc3_ReproPf_gram_injective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3 GlobalTheory.PsCo.Pc3.ReproPf
variable {n : ℕ} (ε : Fin n → Bool)

theorem solution : Repro := by
  intro n ε d
  have hfin : Module.finrank ℂ (Fd ε d) = Module.finrank ℂ (Module.Dual ℂ (Fd ε d)) :=
    (Subspace.dual_finrank_eq).symm
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 (gram_injective ε d)
  let Λ : Module.Dual ℂ (Fd ε d) := (LinearMap.proj (R := ℂ) (φ := fun _ : KG ε => ℂ) 1).comp (Fd ε d).subtype
  obtain ⟨g, hg⟩ := hs Λ
  obtain ⟨Q, hQ, hgQ⟩ := Submodule.mem_map.1 g.2
  refine ⟨Q, (mem_restrictTotalDegree _ _ _).1 hQ, fun P hP => ?_⟩
  have h := LinearMap.congr_fun hg ⟨evL ε P, Submodule.mem_map_of_mem ((mem_restrictTotalDegree _ _ _).2 hP)⟩
  simp only [gram, LinearMap.mk₂_apply, Λ, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.proj_apply] at h
  rw [← hgQ] at h
  exact h.symm
