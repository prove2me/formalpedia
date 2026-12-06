-- Prove2me | solution 1 for GlobalTheory.PullbackGenericTensor.isField_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:09:15.164099+00:00
-- url     : https://prove2.me/submissions/b0c9e58a-5f56-4d50-b8c3-afc90ea1565c

import Mathlib
import Definitions.hex_10.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPointResidueNonzero
import Definitions.hex_97.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPullbackResidueField
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.PullbackGenericTensor
namespace GlobalTheory.PullbackGenericTensor
theorem _root_.solution {A B : Type*} [CommRing A] [CommRing B] [Nontrivial B]
    (φ : A →+* B) (hφ : Function.Surjective φ) (hA : IsField A) : IsField B := by
  refine ⟨exists_pair_ne B, mul_comm, fun {a} ha => ?_⟩
  obtain ⟨b, rfl⟩ := hφ a
  have hb : b ≠ 0 := fun h => ha (by rw [h, map_zero])
  obtain ⟨c, hc⟩ := hA.mul_inv_cancel hb
  exact ⟨φ c, by rw [← map_mul, hc, map_one]⟩
end GlobalTheory.PullbackGenericTensor
