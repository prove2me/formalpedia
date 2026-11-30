-- Prove2me | solution 1 for PI.LocMassTypW.SD.fst_proj_split_matrix_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:55:25.938341+00:00
-- url     : https://prove2.me/submissions/7b25ce76-d505-436d-b00a-b17baa39805a

import Definitions.hex_51.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitDecomp
import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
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
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v)
namespace PI.LocMassTypW
namespace SD
theorem _root_.solution {n : ℕ} (k₁ k₂ : Matrix (Fin n) (Fin n) (Fv F v)) (i j : Fin n) :
    D.π₁ (D.kS k₁ k₂ i j) = k₁ i j := fst_proj_split_element D.he1 D.hsc _ _
end SD
end PI.LocMassTypW
