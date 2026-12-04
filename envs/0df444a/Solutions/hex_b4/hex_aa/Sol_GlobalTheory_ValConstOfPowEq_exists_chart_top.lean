-- Prove2me | solution 1 for GlobalTheory.ValConstOfPowEq.exists_chart_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:28:27.579884+00:00
-- url     : https://prove2.me/submissions/909ef7ef-1973-4e04-ae25-c4fc30b04124

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ValConstOfPowEq
noncomputable section
namespace GlobalTheory.ValConstOfPowEq
theorem _root_.solution {V : Type} [CommRing V] [IsLocalRing V] {X : Scheme.{0}} (L : LB X)
    (hL : L.IsLB) (q : Spec (CommRingCat.of V) ⟶ X) : ∃ i, q ⁻¹ᵁ L.U i = ⊤ := by
  have hc : q.base (IsLocalRing.closedPoint V) ∈ (⨆ i, L.U i : X.Opens) := by rw [hL.cover]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hc
  refine ⟨i, eq_top_iff.2 fun x _ => ?_⟩
  exact ((IsLocalRing.specializes_closedPoint x).map q.continuous).mem_open (L.U i).isOpen hi
end GlobalTheory.ValConstOfPowEq
