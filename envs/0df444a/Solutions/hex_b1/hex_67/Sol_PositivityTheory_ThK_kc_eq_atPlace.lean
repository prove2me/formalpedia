-- Prove2me | solution 1 for PositivityTheory.ThK.kc_eq_atPlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:03:52.798697+00:00
-- url     : https://prove2.me/submissions/a61a5682-afcb-4b0e-aa95-2506984348c1

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_d3.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Kcompact
import Theorems.hex_af.hex_fa.Thm_PositivityTheory_ThK_kc_idem
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK
open scoped Matrix Pointwise
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.EmbChart (atPlace atPlace_mul_right evFin_atPlace)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
attribute [local instance] kc_ring adele_t2Space kc_smul
namespace PositivityTheory.ThK
theorem _root_.solution {v : Pl F} {a : AF F} (ha : At (evFin F v) a) : a = atPlace v (evFin F v a) := by
  conv_lhs => rw [← kc_idem ha]
  rw [smul_eq_mul, atPlace_mul_right, one_mul]
end PositivityTheory.ThK
