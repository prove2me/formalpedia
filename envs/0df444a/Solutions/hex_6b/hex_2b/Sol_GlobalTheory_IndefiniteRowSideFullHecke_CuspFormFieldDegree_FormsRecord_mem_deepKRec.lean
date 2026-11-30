-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.FormsRecord.mem_deepKRec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:06.993271+00:00
-- url     : https://prove2.me/submissions/df83ffd3-bfc8-4bdf-a7db-7fc8235bd596

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_bd.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaWeightHeightConstants
import Definitions.hex_10.hex_c3.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TotallyPositiveExponents
import Definitions.hex_d3.hex_61.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CuspFormNormData
import Theorems.hex_3b.hex_b4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CuspFormFieldDegree_FormsRecord_mem_deepK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree
open Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents
open scoped TensorProduct ComplexOrder
attribute [instance] FormsRecord.acg FormsRecord.modK FormsRecord.fd FormsRecord.coefAcg FormsRecord.coefMod
open GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.FormsRecord
variable {D : D7} (Φ : FormsRecord D) {j : Lift D.R}
namespace GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.FormsRecord
theorem _root_.solution (h : Φ.PositiveExponents) (G : ThetaWeight D j) (T : ℕ) (c : ℝ) (f : Φ.Cusp j G) :
    f ∈ Φ.deepKRec G T c ↔ ∀ (a : Φ.MaxCusp j) (χ : expGroup (Φ.geom a).X),
      (χ : Herm D.host (rho j)) ∈ shallowExponents D j T c (Φ.geom a).X → Φ.fjK a G χ f = 0 := by
  rw [deepKRec, mem_deepK]
  refine ⟨fun H a χ hχ => H a χ hχ.2, fun H a χ hχ => ?_⟩
  by_contra hne
  exact hne (H a χ ⟨⟨χ.2, h j a G χ _ hne⟩, hχ⟩)
end GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.FormsRecord
