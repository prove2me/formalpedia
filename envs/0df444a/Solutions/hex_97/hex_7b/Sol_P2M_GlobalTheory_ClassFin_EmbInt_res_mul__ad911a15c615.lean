-- Prove2me | solution 1 for P2M_GlobalTheory_ClassFin_EmbInt_res_mul__ad911a15c615
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:14:43.257612+00:00
-- url     : https://prove2.me/submissions/5897fc4e-7583-43d6-9f27-d3d275ba8b12

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_b7.hex_28.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GlFreeAlgebraEmbIntegralAndRational

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.EmbInt
namespace GlobalTheory.ClassFin.EmbInt
theorem _root_.solution {R A β κ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype β] [DecidableEq β]
    [Fintype κ] [DecidableEq κ] (b : Module.Basis β R A) (g h : Matrix κ κ A) :
    res b (g * h) = res b g * res b h := by
  ext p q
  simp only [res, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]
end GlobalTheory.ClassFin.EmbInt
