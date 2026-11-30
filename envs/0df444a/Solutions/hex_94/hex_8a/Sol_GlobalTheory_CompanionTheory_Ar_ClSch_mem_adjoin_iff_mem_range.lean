-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ClSch.mem_adjoin_iff_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:27:52.303605+00:00
-- url     : https://prove2.me/submissions/475d2480-9b24-4b87-8604-c3da1b101dc5

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
import Theorems.hex_aa.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_chartVal_mk
import Theorems.hex_f5.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_div_pow_mem_adjoin
import Theorems.hex_bd.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_ev_mem_pow
import Theorems.hex_df.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_ev_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open Polynomial HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.ClSch
theorem _root_.solution {c : κ} (hc : x c ≠ 0) (a : Ω) :
    a ∈ Algebra.adjoin o (Set.range fun j => x j / x c) ↔
      a ∈ (chartVal (coord c) (unit_coord (o := o) hc)).range := by
  constructor
  · intro ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨j, rfl⟩ := ha
      refine ⟨Away.mk (grading o x) (coord_mem c) 1 (coord j) (by simpa using coord_mem j), ?_⟩
      have h1 := chartVal_mk (unit_coord (o := o) hc) (coord_mem c) 1 (coord j)
        (by simpa using coord_mem j)
      rw [ev_coord, ev_coord, pow_one] at h1
      change _ = x j / x c
      rw [eq_div_iff hc]
      exact h1
    | algebraMap r =>
      refine ⟨Away.mk (grading o x) (coord_mem c) 0 (algebraMap o (rees o x) r)
        (by simpa using algebraMap_mem_grading r), ?_⟩
      have h1 := chartVal_mk (unit_coord (o := o) hc) (coord_mem c) 0 (algebraMap o (rees o x) r)
        (by simpa using algebraMap_mem_grading r)
      rw [pow_zero, mul_one, ev_algebraMap] at h1
      exact h1
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  · rintro ⟨z, rfl⟩
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (grading o x) (coord_mem c) z
    have h1 := chartVal_mk (unit_coord (o := o) hc) (coord_mem c) n a ha
    rw [ev_coord] at h1
    have h2 : chartVal (coord c) (unit_coord (o := o) hc) (Away.mk (grading o x) (coord_mem c) n a ha)
        = ev a / x c ^ n := by
      rw [eq_div_iff (pow_ne_zero _ hc)]
      exact h1
    rw [h2]
    refine div_pow_mem_adjoin hc n ?_
    simpa using ev_mem_pow ha
end GlobalTheory.CompanionTheory.Ar.ClSch
