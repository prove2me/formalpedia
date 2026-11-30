-- Prove2me | solution 1 for GlobalTheory.Morita.MatrixUnits.map_partEquiv_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:03:24.936796+00:00
-- url     : https://prove2.me/submissions/272783b3-4d38-4345-8595-1c6dd6df9293

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Morita GlobalTheory.Morita.MatrixUnits
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (U : MatrixUnits R N ι)
namespace GlobalTheory.Morita.MatrixUnits
theorem _root_.solution {L L' : Submodule R N} (hL : U.IsStable L) (hL' : U.IsStable L') (a : ι) :
    (L'.comap L.subtype).map (U.partEquiv hL a).toLinearMap =
      Submodule.pi Set.univ fun _ => (U.cornerPart a L').comap (U.cornerPart a L).subtype := by
  ext v
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_implies,
    Submodule.subtype_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    exact hL' a i x hx
  · intro h
    refine ⟨(U.partEquiv hL a).symm v, ?_, by simp⟩
    refine U.mem_of_forall hL' a fun i => ?_
    have := h i
    have e : ((U.partEquiv hL a) ((U.partEquiv hL a).symm v) i : N) = U.E a i ((U.partEquiv hL a).symm v : N) := rfl
    rw [LinearEquiv.apply_symm_apply] at e
    rw [← e]; exact this
end GlobalTheory.Morita.MatrixUnits
