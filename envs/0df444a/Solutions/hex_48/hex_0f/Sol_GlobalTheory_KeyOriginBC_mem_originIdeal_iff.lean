-- Prove2me | solution 1 for GlobalTheory.KeyOriginBC.mem_originIdeal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:08:17.422234+00:00
-- url     : https://prove2.me/submissions/b81df64b-7607-406c-95fa-05e276d98964

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorFiniteProjectiveBaseChange
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginBC
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] (p : R[X]) :
    p ∈ GlobalTheory.KeyOriginCut.originIdeal R ↔ p.coeff 0 ∈ maximalIdeal R := by
  unfold GlobalTheory.KeyOriginCut.originIdeal
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    rw [Polynomial.coeff_add]
    have hb0 : b.coeff 0 = 0 := by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
      simp
    rw [hb0, add_zero]
    exact (Ideal.mem_map_C_iff.1 ha) 0
  · intro h
    have hp : p = Polynomial.C (p.coeff 0) + (p - Polynomial.C (p.coeff 0)) := by ring
    rw [hp]
    refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h)) (Ideal.mem_sup_right ?_)
    obtain ⟨r, hr⟩ := Polynomial.X_dvd_sub_C (p := p)
    rw [hr]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
end GlobalTheory.KeyOriginBC
