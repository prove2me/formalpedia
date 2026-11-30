-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.relIndex_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:53:46.934447+00:00
-- url     : https://prove2.me/submissions/2853fcf4-dcfc-4a32-aa7c-8a22001cc4da

import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_41.hex_cd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStA
import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
import Theorems.hex_83.hex_b2.Thm_ReciprocityTheory_GeometryOfNumbersTheory_crdEmb_injOn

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
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution {E : Submodule (𝓞 K) V} {r : ℕ} {v : Fin r → V} (hv : IsFrame K E v) :
    (lat0 K r).toAddSubgroup.relIndex (latE hv.2.1 E).toAddSubgroup =
      (Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup.relIndex E.toAddSubgroup := by
  let P : AddSubgroup V := (Submodule.span K (Set.range v)).toAddSubgroup
  have hEP : E.toAddSubgroup ≤ P := fun x hx => hv.2.2 hx
  have hHP : (Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup ≤ P :=
    fun x hx => hEP (span_le_E hv hx)
  let f := (crdEmb hv.2.1).comp P.subtype
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (crdEmb_injOn hv.2.1 a.2 b.2 hab)
  have key : ∀ X : AddSubgroup V, X ≤ P → X.map (crdEmb hv.2.1) = (X.addSubgroupOf P).map f := by
    intro X hX
    rw [← AddSubgroup.map_map, AddSubgroup.addSubgroupOf_map_subtype, inf_of_le_left hX]
  rw [← map_span_crdEmb hv.2.1]
  change ((Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup.map (crdEmb hv.2.1)).relIndex
    (E.toAddSubgroup.map (crdEmb hv.2.1)) = _
  rw [key _ hHP, key _ hEP, AddSubgroup.relIndex_map_map_of_injective _ _ hf,
    AddSubgroup.relIndex_addSubgroupOf hEP]
end ReciprocityTheory.GeometryOfNumbersTheory
