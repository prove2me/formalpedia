-- Prove2me | solution 1 for GlobalTheory.MeasTupleEq.index_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:10:05.147136+00:00
-- url     : https://prove2.me/submissions/d73f5188-c941-46a0-98ea-31f4eaaf6127

import Mathlib
import Definitions.hex_1d.hex_b6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedMY
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnramifiedMeasureTuples
import Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsEmptyPlacesReferenceTuple
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MyTiedNotMeasTupleTied
import Theorems.hex_06.hex_b6.Thm_GlobalTheory_MeasTupleEq_index_upper_eq_lower
import Theorems.hex_56.hex_cd.Thm_GlobalTheory_MeasTupleEq_eq_indexValue
import Theorems.hex_16.hex_f7.Thm_Formalism_UG_P_tjcosets_arith
import Theorems.hex_0e.hex_f9.Thm_Formalism_UG_P_tjcosets_ff_count
import Theorems.hex_4b.hex_55.Thm_Formalism_UG_P_tjcosets_prod_shift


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
theorem _root_.solution (k : Type) [Field k] [Fintype k] (r d : ℕ) :
    ((parahoric (⊥ : Ideal k) r d).index : ℝ) = indexValue (Fintype.card k : ℝ) r d := by
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  have h := tjcosets_arith _ (r + d) r _ hq (by omega) (tjcosets_ff_count (𝔽 := k) (r + d) r (by omega))
  have h2 := tjcosets_prod_shift (Fintype.card k : ℤ) d r
  rw [add_comm d r, ← h, ← index_upper_eq_lower, mul_comm] at h2
  apply eq_indexValue (by exact_mod_cast hq)
  exact_mod_cast h2
end GlobalTheory.MeasTupleEq
