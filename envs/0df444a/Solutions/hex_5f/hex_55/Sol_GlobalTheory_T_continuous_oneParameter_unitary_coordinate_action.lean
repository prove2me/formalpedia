-- Prove2me | solution 1 for GlobalTheory.T.continuous_oneParameter_unitary_coordinate_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:15:05.046713+00:00
-- url     : https://prove2.me/submissions/5bee72e2-ba29-4680-a238-728b16d8f68d

import Mathlib
import Definitions.hex_57.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousOneParameterUnitaryCoordinateAction
import Mathlib
import Definitions.hex_e1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchActOne
import Definitions.hex_1d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousOneParameterUnitaryCoordinateActionStatement
import Theorems.hex_13.hex_bb.Thm_GlobalTheory_ArchLine_continuous_archAct_line
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord GlobalTheory.ArchLine
open scoped Matrix Classical SchwartzMap
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
    {X : Spc F E n} {W : Spc F E d} (M : Model σ X W), ∀ γ ∈ Lines σ W,
    ∀ v : (Fin n × Fin d → mixedEmbedding.mixedSpace F) × (Fin n × Fin d → mixedEmbedding.mixedSpace F),
      Continuous fun t : ℝ => archAct M (γ (Multiplicative.ofAdd t)) v := by
  first | exact @GlobalTheory.ArchLine.continuous_archAct_line | exact GlobalTheory.ArchLine.continuous_archAct_line | (intros; apply GlobalTheory.ArchLine.continuous_archAct_line <;> assumption)
end _root_.GlobalTheory.T
