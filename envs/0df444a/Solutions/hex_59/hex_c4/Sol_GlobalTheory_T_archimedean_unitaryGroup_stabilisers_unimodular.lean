-- Prove2me | solution 1 for GlobalTheory.T.archimedean_unitaryGroup_stabilisers_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:36:14.885042+00:00
-- url     : https://prove2.me/submissions/f3c1944a-7754-40ff-83ca-85ab1ab583fc

import Mathlib
import Definitions.hex_50.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ArchimedeanUnitaryGroupStabilisersUnimodular
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_49.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ArchimedeanUnitaryGroupStabilisersUnimodularStatement
import Theorems.hex_a6.hex_ea.Thm_GlobalTheory_ArchUnitaryUnimod_unimodularOver_infinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → UnimodularOver (Ainf F) σ J := by
  first | exact @GlobalTheory.ArchUnitaryUnimod.unimodularOver_infinite | exact GlobalTheory.ArchUnitaryUnimod.unimodularOver_infinite | (intros; apply GlobalTheory.ArchUnitaryUnimod.unimodularOver_infinite <;> assumption)
end _root_.GlobalTheory.T
