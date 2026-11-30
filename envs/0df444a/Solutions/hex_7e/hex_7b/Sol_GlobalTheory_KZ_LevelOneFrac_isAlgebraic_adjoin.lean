-- Prove2me | solution 1 for GlobalTheory.KZ.LevelOneFrac.isAlgebraic_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:59:43.321306+00:00
-- url     : https://prove2.me/submissions/1a454457-16a1-44e8-9225-2124882f7cbe

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_b2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariant
import Theorems.hex_21.hex_ae.Thm_GlobalTheory_KZ_LevelOneFrac_exists_denom_finset
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.LevelOneFrac
open Filter Topology Polynomial
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.LevelOneFrac
theorem _root_.solution (X : Tower Ω ε) (f : X.K) : IsAlgebraic (Algebra.adjoin Ω {X.jK}) f := by
  classical
  obtain ⟨p, hp0, hpf⟩ := X.alg_j f
  obtain ⟨d, hd, hd0, hds⟩ := exists_denom_finset X (p.support.image (fun i => (p.coeff i : X.K)))
    (by
      intro c hc
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
      exact (p.coeff i).2)
  let P : X.K[X] := C d * p.map (algebraMap (IntermediateField.adjoin Ω {X.jK}) X.K)
  have hlift : P ∈ Polynomial.lifts (algebraMap (Algebra.adjoin Ω {X.jK}) X.K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ∈ p.support
    · refine ⟨⟨_, hds _ (Finset.mem_image_of_mem _ hn)⟩, ?_⟩
      simp [P, coeff_C_mul]
    · have h0 : p.coeff n = 0 := Polynomial.notMem_support_iff.1 hn
      refine ⟨0, ?_⟩
      simp [P, coeff_C_mul, h0]
  obtain ⟨q, hq⟩ := hlift
  rw [Polynomial.coe_mapRingHom] at hq
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    have h2 := hq.symm
    simp only [P, mul_eq_zero, Polynomial.C_eq_zero, Polynomial.map_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact hd0 h2
    · exact hp0 h2
  · rw [aeval_def, eval₂_eq_eval_map, hq]
    simp only [P, eval_mul, eval_C, eval_map, ← aeval_def, hpf, mul_zero]
end GlobalTheory.KZ.LevelOneFrac
