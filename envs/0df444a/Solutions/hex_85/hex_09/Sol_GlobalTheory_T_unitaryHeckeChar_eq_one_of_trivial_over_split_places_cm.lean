-- Prove2me | solution 1 for GlobalTheory.T.unitaryHeckeChar_eq_one_of_trivial_over_split_places_cm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:39:26.944492+00:00
-- url     : https://prove2.me/submissions/9fa09874-6959-4ef2-a190-ef09383e6893

import Mathlib
import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
import Definitions.hex_30.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharEqOneOfTrivialOverSplitPlacesCm
import Definitions.hex_ab.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharEqOneOfTrivialOverSplitPlacesCmStatement
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_HeckeSplitBase_heckeChar_eq_one_of_split
import Theorems.hex_e5.hex_7e.Thm_GlobalTheory_HeckeSplitGen_heckeChar_eq_one_of_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∀ ν : (AF F ⊗[F] E)ˣ →* Circle, IsHeckeCharF ν →
      (∀ e, IsSplitIdemF σ e → ∀ x : (AF F ⊗[F] E)ˣ, (e + cAF σ e) * ((x : AF F ⊗[F] E) - 1) = (x : AF F ⊗[F] E) - 1 →
        ν x = 1) → ∀ x, ν x = 1 := by
  first | exact @GlobalTheory.HeckeSplitBase.heckeChar_eq_one_of_split | exact GlobalTheory.HeckeSplitBase.heckeChar_eq_one_of_split | (intros; apply GlobalTheory.HeckeSplitBase.heckeChar_eq_one_of_split <;> assumption)
end _root_.GlobalTheory.T
