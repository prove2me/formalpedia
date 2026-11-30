-- Prove2me | solution 1 for GlobalTheory.UnimodTransvect.reach_first_unimod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:42:35.708035+00:00
-- url     : https://prove2.me/submissions/f15dded9-6f92-403c-8fa7-1f990500fe5f

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_06.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsGLMovingUnimodularPairToLastBasis
import Theorems.hex_68.hex_8d.Thm_GlobalTheory_UnimodTransvect_tv_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
noncomputable section
open GlobalTheory GlobalTheory.UnimodTransvect
variable {R : Type} [CommRing R] {m : Type} [Fintype m] [DecidableEq m]
variable {n : ℕ}
namespace GlobalTheory.UnimodTransvect
theorem _root_.solution {s : ℕ} (hS : StableRangeLe R s) (hn : s ≤ n) (v f : Fin (n + 1) → R)
    (hfv : f ⬝ᵥ v = 1) :
    ∃ g : GL (Fin (n + 1)) R, ∃ c : Fin n → R, ∑ i, c i * ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *ᵥ v) i.castSucc = 1 := by
  have hU : Unimodular R v := by
    unfold Unimodular
    rw [Ideal.eq_top_iff_one, ← hfv, Ideal.mem_span_range_iff_exists_fun]
    exact ⟨f, rfl⟩
  obtain ⟨t, ht⟩ := hS n hn v hU
  unfold Unimodular at ht
  have h1 : (1 : R) ∈ Ideal.span (Set.range fun i => v i.castSucc + t i * v (Fin.last n)) := by
    rw [ht]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  obtain ⟨a, ha⟩ : ∃ a : Fin (n + 1) → R, a = Fin.snoc t 0 := ⟨_, rfl⟩
  have hal : a (Fin.last n) = 0 := by simp [ha]
  refine ⟨tv a (Pi.single (Fin.last n) 1) (by rw [single_dotProduct, hal, mul_zero]), c, ?_⟩
  refine (Finset.sum_congr rfl fun i _ => ?_).trans hc
  rw [tv_mulVec, single_dotProduct, one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [ha, Fin.snoc_castSucc]
  ring
end GlobalTheory.UnimodTransvect
