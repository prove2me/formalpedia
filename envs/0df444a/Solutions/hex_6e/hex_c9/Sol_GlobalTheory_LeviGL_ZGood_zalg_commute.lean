-- Prove2me | solution 1 for GlobalTheory.LeviGL.ZGood.zalg_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:45.902731+00:00
-- url     : https://prove2.me/submissions/d1d66f24-4228-44b5-941b-96f15228f289

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_8a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerpEmb
import Definitions.hex_22.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalTypes
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_f5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteCompactRep
import Definitions.hex_33.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEvalEqTop
import Definitions.hex_ff.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteCap
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Definitions.hex_f1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExpand
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_6c.hex_4d.Thm_GlobalTheory_QuantumMinorCharts_commute_of_mem_Zalg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.LeviGL GlobalTheory.LeviGL.ZGood
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.LeviGL.ZGood
theorem _root_.solution {z z' : Module.End ℂ (Sm E a)} (hz : z ∈ Zalg E a) (hz' : z' ∈ Zalg E a) : Commute z z' := by
  first
  | exact @_root_.GlobalTheory.QuantumMinorCharts.commute_of_mem_Zalg
  | exact _root_.GlobalTheory.QuantumMinorCharts.commute_of_mem_Zalg
  | (apply _root_.GlobalTheory.QuantumMinorCharts.commute_of_mem_Zalg <;> assumption)
  | (intros; apply _root_.GlobalTheory.QuantumMinorCharts.commute_of_mem_Zalg <;> assumption)
  | (intros; apply @_root_.GlobalTheory.QuantumMinorCharts.commute_of_mem_Zalg <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.QuantumMinorCharts.commute_of_mem_Zalg ..)
end GlobalTheory.LeviGL.ZGood
