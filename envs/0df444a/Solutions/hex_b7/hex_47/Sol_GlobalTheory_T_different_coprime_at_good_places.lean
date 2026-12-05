-- Prove2me | solution 1 for GlobalTheory.T.different_coprime_at_good_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T23:44:32.938607+00:00
-- url     : https://prove2.me/submissions/120fa811-c705-4e63-8491-1cd745b7acec

import Mathlib
import Definitions.hex_35.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlaces
import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_25.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlacesStatement
import Theorems.hex_88.hex_fa.Thm_GlobalTheory_DiffCoprimeP_count_diffE_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ v ∈ B.P, ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v → FractionalIdeal.count E w (diffE E) = 0 := by
  first | exact @GlobalTheory.DiffCoprimeP.count_diffE_eq_zero | exact GlobalTheory.DiffCoprimeP.count_diffE_eq_zero | (intros; apply GlobalTheory.DiffCoprimeP.count_diffE_eq_zero <;> assumption)
end _root_.GlobalTheory.T
