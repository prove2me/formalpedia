-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.qC_crdEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:50:55.385134+00:00
-- url     : https://prove2.me/submissions/c1135e8c-87bf-425d-b8a7-39e69fb0b2d5

import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
import Definitions.hex_bc.hex_f3.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStC
import Theorems.hex_2f.hex_93.Thm_ReciprocityTheory_GeometryOfNumbersTheory_form_eq_qC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution (h : HermFam K V) {r : ℕ} {v : Fin r → V}
    (hli : LinearIndependent K v) {x : V} (hx : x ∈ Submodule.span K (Set.range v))
    (w : {w : InfinitePlace K // w.IsComplex}) :
    qC (h.gram w.1.embedding v) (fun i => (crdEmb hli x i).2 w) = (h.form w.1.embedding x x).re := by
  exact (form_eq_qC h w.1.embedding hli hx).symm
end ReciprocityTheory.GeometryOfNumbersTheory
