-- Prove2me | solution 1 for PI.LocMassTypL.fst_coordinate_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:55:24.887848+00:00
-- url     : https://prove2.me/submissions/567dc039-fb73-44c6-afaa-f902f5f3890b

import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Definitions.hex_36.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_LatBasis
import Definitions.hex_e9.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_MemSecondProjectionIff
import Theorems.hex_42.hex_b5.Thm_PI_LocMassTypW_fst_proj_split_element


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypL
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
  PI.LocMassTypW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v) {n : ℕ}
namespace PI.LocMassTypL
theorem _root_.solution (a b : Fin n → Fv F v) : c1 D (mkV D a b) = a := by
  funext i
  exact fst_proj_split_element D.he1 D.hsc (a i) (b i)
end PI.LocMassTypL
