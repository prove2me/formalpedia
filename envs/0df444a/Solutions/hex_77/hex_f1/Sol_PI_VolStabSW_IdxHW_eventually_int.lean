-- Prove2me | solution 1 for PI.VolStabSW.IdxHW.eventually_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:12:59.148538+00:00
-- url     : https://prove2.me/submissions/9fbab504-656f-413f-9816-89e4fadc0360

import Mathlib
import Definitions.hex_be.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensIdxH
import Definitions.hex_f3.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensIdxA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open scoped TensorProduct
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PI.VolStabSW.IdxHW
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d : ℕ}
  (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F)) (σ : E →ₐ[F] E)
namespace PI.VolStabSW.IdxHW
theorem _root_.solution (x : F) :
    ∀ᶠ v in cofinite, algebraMap F (Fv F v) x ∈ v.adicCompletionIntegers F :=
  (algebraMap F (FiniteAdeleRing (𝓞 F) F) x).eventually
end PI.VolStabSW.IdxHW
