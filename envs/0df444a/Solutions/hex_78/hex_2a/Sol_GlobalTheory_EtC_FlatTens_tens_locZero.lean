-- Prove2me | solution 1 for GlobalTheory.EtC.FlatTens.tens_locZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:43:47.627612+00:00
-- url     : https://prove2.me/submissions/43782fac-f376-41ef-b547-abe45bad1135

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocForallFinset
import Definitions.hex_a7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorOfFlatComplexes
import Theorems.hex_a8.hex_7b.Thm_GlobalTheory_EtC_FlatTens_tensor_locally_zero_of_exact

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
open TensorProduct
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.FlatTens
theorem _root_.solution {ι : Type} {A B M N : ι → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)} (f : ∀ i, A i ⟶ M i)
    (g : ∀ i, B i ⟶ N i)
    (hfs : ∀ i (U : Scheme.{0}) (y : (M i).obj (op U)), Loc U fun V k => ∃ x, ((f i).app (op V)).hom x = ((M i).map k.op).hom y)
    (hgs : ∀ i (U : Scheme.{0}) (y : (N i).obj (op U)), Loc U fun V k => ∃ x, ((g i).app (op V)).hom x = ((N i).map k.op).hom y)
    (hfi : ∀ i (U : Scheme.{0}) (x : (A i).obj (op U)), ((f i).app (op U)).hom x = 0 → x ∈ locZero (A i) U)
    (hgi : ∀ i (U : Scheme.{0}) (x : (B i).obj (op U)), ((g i).app (op U)).hom x = 0 → x ∈ locZero (B i) U)
    (U : Scheme.{0}) (x : (tensP A B).obj (op U)) (hx : ((tensMap f g).app (op U)).hom x = 0) :
    x ∈ locZero (tensP A B) U := by
  classical
  let x' : ⨁ i, (A i).obj (op U) ⊗[ULift.{1} R] (B i).obj (op U) := x
  have hc : ∀ i, TensorProduct.map ((f i).app (op U)).hom ((g i).app (op U)).hom (x' i) = 0 := fun i =>
    congrArg (fun z : ⨁ i, (M i).obj (op U) ⊗[ULift.{1} R] (N i).obj (op U) => z i) hx
  have hof : ∀ i (y : (A i).obj (op U) ⊗[ULift.{1} R] (B i).obj (op U)), y ∈ locZero2 (A i) (B i) U →
      DirectSum.of (fun i => (A i).obj (op U) ⊗[ULift.{1} R] (B i).obj (op U)) i y ∈ locZero (tensP A B) U := by
    intro i y hy
    refine loc_mono (fun V k h => ?_) hy
    change DirectSum.lmap _ (DirectSum.of (fun i => (A i).obj (op U) ⊗[ULift.{1} R] (B i).obj (op U)) i y) = 0
    rw [DirectSum.lmap_of]
    exact (congrArg _ h).trans (map_zero _)
  have hx' : x = ∑ i ∈ x'.support, DirectSum.of _ i (x' i) := (DirectSum.sum_support_of x').symm
  rw [hx']
  exact Submodule.sum_mem _ fun i _ => hof i _ (tensor_locally_zero_of_exact (f i) (g i) (hfs i) (hgs i) (hfi i) (hgi i) U _ (hc i))
end GlobalTheory.EtC.FlatTens
