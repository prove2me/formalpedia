-- Prove2me | solution 1 for PI.LocMassTypW.SD.ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:51:06.153804+00:00
-- url     : https://prove2.me/submissions/8fc78b90-72e6-4291-b073-39860af6810d

import Definitions.hex_51.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitDecomp
import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Theorems.hex_b9.hex_9d.Thm_PI_LocMassTypW_split_ext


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
theorem _root_.solution {x y : Fv F v ⊗[F] E} (hx : D.π₁ x = D.π₁ y) (hy : D.π₂ x = D.π₂ y) : x = y :=
  split_ext v D.h1 D.h2 hx hy
end SD
end PI.LocMassTypW
