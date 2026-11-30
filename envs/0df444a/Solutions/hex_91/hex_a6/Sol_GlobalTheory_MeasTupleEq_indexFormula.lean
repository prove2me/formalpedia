-- Prove2me | solution 1 for GlobalTheory.MeasTupleEq.indexFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:24:20.222177+00:00
-- url     : https://prove2.me/submissions/af4bea9f-a860-4e7a-a117-0ba5b2303e7c

import Mathlib
import Definitions.hex_1d.hex_b6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedMY
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnramifiedMeasureTuples
import Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsEmptyPlacesReferenceTuple
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MyTiedNotMeasTupleTied
import Theorems.hex_3a.hex_b1.Thm_GlobalTheory_MeasTupleEq_index_parahoric
import Theorems.hex_67.hex_7d.Thm_GlobalTheory_MeasTupleEq_index_field
import Theorems.hex_cd.hex_7d.Thm_Formalism_UG_P_tjcosets_card_residue
import Theorems.hex_8b.hex_be.Thm_Formalism_UG_P_tjcosets_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedMeasureTuples Formalism.UG.P
open GlobalTheory GlobalTheory.MeasTupleEq
namespace GlobalTheory.MeasTupleEq
theorem _root_.solution : IndexFormula := by
  intro F _ _ v r d
  haveI : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) := tjcosets_finite v
  letI := Fintype.ofFinite (IsLocalRing.ResidueField (v.adicCompletionIntegers F))
  have hc := tjcosets_card_residue v
  rw [Nat.card_eq_fintype_card] at hc
  unfold localIndex
  rw [index_parahoric, index_field, hc]
  rfl
end GlobalTheory.MeasTupleEq
