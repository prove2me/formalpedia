-- Prove2me | solution 1 for GlobalTheory.BlockComplement.HasTrace.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:17:07.421576+00:00
-- url     : https://prove2.me/submissions/d9e3b375-c890-468a-b467-cbe738cf6bf2

import Mathlib
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CongruenceMaxGalois
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEigenvectorOfTraceEqAddCharacter
import Definitions.hex_c5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixOfSaturated
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockComplement
open GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open scoped Pointwise
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable (N : NData R H what₂)
variable {N}
variable (A : NAut N) (i : N.Loc)
variable {A i}
namespace GlobalTheory.BlockComplement
namespace HasTrace
theorem _root_.solution {F F' : PlE H → ℂ} (h : HasTrace A i F)
    (e : ∀ᶠ w in Filter.cofinite, IsSplitPl H w → F w = F' w) : HasTrace A i F' := by
  obtain ⟨T, h1, h2, h3⟩ := h
  refine ⟨T, h1, h2, ?_⟩
  filter_upwards [h3, e] with w h4 h5 hw B σ hB hσ using (h4 hw B σ hB hσ).trans (h5 hw)
end HasTrace
end GlobalTheory.BlockComplement
