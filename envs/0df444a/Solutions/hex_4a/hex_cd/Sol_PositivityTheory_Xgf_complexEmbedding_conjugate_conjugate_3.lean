-- Prove2me | solution 3 for PositivityTheory.Xgf.complexEmbedding_conjugate_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:00:35.876557+00:00
-- url     : https://prove2.me/submissions/34be5397-9eae-4884-a7c8-2f005a3c065e

import Definitions.hex_d1.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestMore
import Definitions.hex_7c.hex_e1.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsIntegerNearConjVector
import Definitions.hex_75.hex_3b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsIntegralPosDefPerturbation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf
theorem solution {E : Type} [Field E] (τ : E →+* ℂ) :
    ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = τ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ComplexEmbedding.conjugate; first | rfl | ring | abel | norm_num | simp_all | grind)
