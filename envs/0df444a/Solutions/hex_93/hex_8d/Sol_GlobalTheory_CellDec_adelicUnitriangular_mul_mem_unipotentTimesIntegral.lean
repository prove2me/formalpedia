-- Prove2me | solution 1 for GlobalTheory.CellDec.adelicUnitriangular_mul_mem_unipotentTimesIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:53:08.692994+00:00
-- url     : https://prove2.me/submissions/ee649c07-8c89-400f-ba99-b8b7d7ce809b

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_4f.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LeviEmbMemNormalizerLower
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CellDec
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.CellDec
theorem _root_.solution {S : Finset (HeightOneSpectrum (𝓞 E))} {u g : GA E n} (hu : u ∈ NA E n) (hg : g ∈ C0 E n S) :
    u * g ∈ C0 E n S := by
  obtain ⟨v, hv, k, hk, rfl⟩ := hg
  exact ⟨u * v, mul_mem hu hv, k, hk, (mul_assoc _ _ _).symm⟩
end GlobalTheory.CellDec
