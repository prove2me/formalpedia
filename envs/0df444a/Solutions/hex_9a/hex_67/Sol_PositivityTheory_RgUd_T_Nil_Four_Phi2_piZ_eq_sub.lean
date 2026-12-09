-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Four.Phi2.piZ_eq_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T18:43:10.1196+00:00
-- url     : https://prove2.me/submissions/312df03a-754b-4dc5-9fa8-1885a9eb8cec

import Definitions.hex_28.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_CompP
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoxInvariantSnd
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_9f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AddCharConductorIntegersContinuousNeOneStatement
import Definitions.hex_b9.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_EInjective
import Theorems.hex_ca.hex_a1.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_exists_E
import Theorems.hex_b9.hex_0b.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_D_Z
import Theorems.hex_ca.hex_8c.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_sub_pi_mem
import Theorems.hex_de.hex_73.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_Pr_E
import Theorems.hex_23.hex_62.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_Pr_add
import Theorems.hex_5b.hex_18.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_Pr_of_D

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four PositivityTheory.RgUd.T.Nil.Four.Phi2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  (Z : Subalgebra k (Matrix (Fin n) (Fin n) k))
variable {Z}
variable (Z)
variable {Z}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.T.Nil.Four.Phi2
theorem _root_.solution (hZ : CR Z) (h : Hyp Z) {x : Matrix (Fin n) (Fin n) k} (hx : x ∈ Bz Z) :
    piZ Z x = x - Pr Z x := by
  obtain ⟨v, hv⟩ := exists_E Z (sub_pi_mem hZ h hx)
  have hP : Pr Z x = x - piZ Z x := by
    calc Pr Z x = Pr Z ((x - piZ Z x) + piZ Z x) := by rw [sub_add_cancel]
      _ = Pr Z (x - piZ Z x) + Pr Z (piZ Z x) := Pr_add _ _
      _ = x - piZ Z x := by rw [← hv, Pr_E hZ h, Pr_of_D hZ h (D_Z Z (h.pi_mem x)), add_zero]
  rw [hP, sub_sub_cancel]
end PositivityTheory.RgUd.T.Nil.Four.Phi2
