-- Prove2me | solution 1 for PI.LocMassTypW.SD.extV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:59:13.07207+00:00
-- url     : https://prove2.me/submissions/14537f5c-d79c-415d-a03b-d3e3b70c8577

import Definitions.hex_51.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitDecomp
import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v)
namespace PI.LocMassTypW
namespace SD
theorem _root_.solution {n : ℕ} {x y : Fin n → Fv F v ⊗[F] E} (hx : ∀ i, D.π₁ (x i) = D.π₁ (y i))
    (hy : ∀ i, D.π₂ (x i) = D.π₂ (y i)) : x = y := by
  funext i; exact D.ext (hx i) (hy i)
end SD
end PI.LocMassTypW
