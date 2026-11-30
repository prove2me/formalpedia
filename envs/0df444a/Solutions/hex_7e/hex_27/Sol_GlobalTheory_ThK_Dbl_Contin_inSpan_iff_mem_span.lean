-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Contin.inSpan_iff_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:17:58.781684+00:00
-- url     : https://prove2.me/submissions/a80bdd4d-40e1-476f-8722-8708fddc9363

import Mathlib
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ee.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetSeparating

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Contin
namespace GlobalTheory.ThK.Dbl.Contin
theorem _root_.solution {G : Type} [Mul G] (f f' w w' : G → ℂ) :
    InSpan f f' w w' ↔ (w, w') ∈ Submodule.span ℂ
      (Set.range fun y : G => ((fun h => f (h * y)), (fun h => f' (h * y)))) := by
  classical
  rw [Submodule.mem_span_set']
  constructor
  · rintro ⟨n, y, c, rfl, rfl⟩
    refine ⟨n, c, fun j => ⟨_, y j, rfl⟩, ?_⟩
    ext h <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  · rintro ⟨n, c, g, hg⟩
    choose y hy using fun j => (g j).2
    refine ⟨n, y, c, ?_, ?_⟩
    · have : w = (∑ i, c i • (g i : (G → ℂ) × (G → ℂ))).1 := by rw [hg]
      rw [this]; ext h
      simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hy j]
    · have : w' = (∑ i, c i • (g i : (G → ℂ) × (G → ℂ))).2 := by rw [hg]
      rw [this]; ext h
      simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hy j]
end GlobalTheory.ThK.Dbl.Contin
