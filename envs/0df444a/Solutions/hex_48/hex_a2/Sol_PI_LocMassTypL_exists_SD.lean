-- Prove2me | solution 1 for PI.LocMassTypL.exists_SD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:32:24.884396+00:00
-- url     : https://prove2.me/submissions/16420bc9-539e-4643-af66-5b605ad7e46d

import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Definitions.hex_36.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_LatBasis
import Definitions.hex_e9.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_MemSecondProjectionIff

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
namespace PI.LocMassTypL
theorem _root_.solution (hS : SplitR) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) (hStd : StdHyp σ J ψ) (hUn : UnramAt (E := E) v)
    (hEta : etaV (E := E) v = 1) : Nonempty (SD σ v) := by
  obtain ⟨e, π₁, π₂, -, -, h1, h2, he1, he2, hsc, hσ2, hσ1, hO⟩ := hS σ J ψ v hStd hUn hEta
  exact ⟨⟨e, π₁, π₂, h1, h2, he1, he2, hsc, hσ1, hσ2, hO⟩⟩
end PI.LocMassTypL
