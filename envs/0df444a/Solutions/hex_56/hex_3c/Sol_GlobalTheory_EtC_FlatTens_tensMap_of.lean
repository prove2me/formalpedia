-- Prove2me | solution 1 for GlobalTheory.EtC.FlatTens.tensMap_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:24:45.259695+00:00
-- url     : https://prove2.me/submissions/fdaded5b-39e9-47f4-956f-71966855902f

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocForallFinset
import Definitions.hex_a7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorOfFlatComplexes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FlatTens
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.FlatTens
theorem _root_.solution {ι : Type} [DecidableEq ι] {A B M N : ι → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)}
    (f : ∀ i, A i ⟶ M i) (g : ∀ i, B i ⟶ N i) (U : Scheme.{0}ᵒᵖ) (i : ι) (a : (A i).obj U) (b : (B i).obj U) :
    ((tensMap f g).app U).hom (DirectSum.of (fun i => (A i).obj U ⊗[ULift.{1} R] (B i).obj U) i (a ⊗ₜ b)) =
      DirectSum.of (fun i => (M i).obj U ⊗[ULift.{1} R] (N i).obj U) i (((f i).app U).hom a ⊗ₜ ((g i).app U).hom b) := by
  exact (DirectSum.lmap_of (fun i => TensorProduct.map ((f i).app U).hom ((g i).app U).hom) i (a ⊗ₜ b)).trans
    (by rw [TensorProduct.map_tmul])
end GlobalTheory.EtC.FlatTens
