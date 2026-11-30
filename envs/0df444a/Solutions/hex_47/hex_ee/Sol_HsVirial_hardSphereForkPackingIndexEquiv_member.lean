-- Prove2me | solution 1 for HsVirial.hardSphereForkPackingIndexEquiv_member
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:49:22.494242+00:00
-- url     : https://prove2.me/submissions/4023c398-972b-4e15-b7f3-03fc54de11dc

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P)
    (i : Fin P.card) (j : Fin 2) :
    hardSphereForkPackingIndexEquiv hT hP
        (Fin.castAdd (hardSphereForkPackingComplementCard hT hP)
          (@finProdFinEquiv P.card 2 (i, j))) =
    hardSphereForkPackingMemberIndexFin hT hP (i, j) := by
  have hfin := (@finProdFinEquiv P.card 2).symm_apply_apply (i, j)
  have hfirst := congrArg Prod.fst hfin
  have hsecond := congrArg Prod.snd hfin
  have hdiv : (@finProdFinEquiv P.card 2 (i, j)).divNat = i := by
    change (@finProdFinEquiv P.card 2 (i, j)).divNat = i at hfirst
    exact hfirst
  have hmod : (@finProdFinEquiv P.card 2 (i, j)).modNat = j := by
    change (@finProdFinEquiv P.card 2 (i, j)).modNat = j at hsecond
    exact hsecond
  simp [hardSphereForkPackingIndexEquiv,
    hardSphereForkPackingSelectedEquiv,
    hardSphereForkPackingSelectedIndices]
  change hardSphereForkPackingFlatMemberIndex hT hP (@finProdFinEquiv P.card 2 (i, j)) = _
  simp [hardSphereForkPackingFlatMemberIndex,
    hardSphereForkPackingMemberIndexFin, hdiv, hmod]
end HsVirial
