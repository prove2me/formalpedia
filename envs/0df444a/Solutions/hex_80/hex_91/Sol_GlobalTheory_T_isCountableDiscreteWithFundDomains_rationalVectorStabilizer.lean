-- Prove2me | solution 1 for GlobalTheory.T.isCountableDiscreteWithFundDomains_rationalVectorStabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:59:59.705591+00:00
-- url     : https://prove2.me/submissions/229a1c48-fea8-4672-a4bd-733d4e40dca2

import Mathlib
import Definitions.hex_0d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsCountableDiscreteWithFundDomainsRationalVector
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_b0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsCountableDiscreteWithFundDomainsRationalVectorStatement
import Theorems.hex_ba.hex_a4.Thm_GlobalTheory_RationalStabiliserDomains_isDiscreteWithDomains_HstabFin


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ x : Fin 1 → Fin M → E, hE σ J (x 0) (x 0) ≠ 0 → IsDiscreteWithDomains (HstabFin (AF F) σ J x) := by
  first | exact @GlobalTheory.RationalStabiliserDomains.isDiscreteWithDomains_HstabFin | exact GlobalTheory.RationalStabiliserDomains.isDiscreteWithDomains_HstabFin | (intros; apply GlobalTheory.RationalStabiliserDomains.isDiscreteWithDomains_HstabFin <;> assumption)
end _root_.GlobalTheory.T
