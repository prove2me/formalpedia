-- Prove2me | solution 1 for GlobalTheory.T.heckeChar_eq_one_of_trivial_splitPlaces_CM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:07:39.288484+00:00
-- url     : https://prove2.me/submissions/c65137ca-1c34-4649-8393-95c23371b435

import Mathlib
import Mathlib
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_20.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharEqOneOfTrivialSplitPlacesCM
import Definitions.hex_36.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharEqOneOfTrivialSplitPlacesCMStatement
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ ν : (AF F ⊗[F] E)ˣ →* Circle, IsHeckeCharF ν →
      (∀ e, IsSplitIdemF σ e → ∀ x : (AF F ⊗[F] E)ˣ, (e + cAF σ e) * ((x : AF F ⊗[F] E) - 1) = (x : AF F ⊗[F] E) - 1 → ν x = 1) →
      ∀ x, ν x = 1 := by
  first | exact @GlobalTheory.HeckeSplitGen.heckeChar_eq_one_of_split | exact GlobalTheory.HeckeSplitGen.heckeChar_eq_one_of_split | (intros; apply GlobalTheory.HeckeSplitGen.heckeChar_eq_one_of_split <;> assumption)
end _root_.GlobalTheory.T
