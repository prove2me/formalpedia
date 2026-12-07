-- Prove2me | solution 1 for GlobalTheory.T.content_ideal_local_lattice_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:18:36.853437+00:00
-- url     : https://prove2.me/submissions/10bf6ee1-04f3-446d-9a99-7520bdf906e2

import Mathlib
import Definitions.hex_e0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContentIdealLocalLatticeValuation
import Mathlib
import Definitions.hex_ff.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightSmulInvariant
import Definitions.hex_c4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpow
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_02.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContentIdealLocalLatticeValuationStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_1b.hex_bc.Thm_GlobalTheory_LineLocVal_valAt_le_of_smul_mem_latLoc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open IsDedekindDomain
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ)
    (L : Submodule (𝓞 E) (Fin n → E)), Submodule.IsLattice E L → ∀ u : Fin n → E, u ≠ 0 →
    ∀ I : FractionalIdeal (𝓞 E)⁰ E, I ≠ 0 → (∀ c : E, c ∈ I ↔ c • u ∈ L) →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (c : Fv F v ⊗[F] E),
      (c • fun i => (1 : Fv F v) ⊗ₜ[F] u i) ∈ latLoc F L v →
      ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v →
          GlobalTheory.UnrTate.valAt v w c ≤ WithZero.exp (-FractionalIdeal.count E w I) := by
  first | exact @GlobalTheory.LineLocVal.valAt_le_of_smul_mem_latLoc | exact GlobalTheory.LineLocVal.valAt_le_of_smul_mem_latLoc | (intros; apply GlobalTheory.LineLocVal.valAt_le_of_smul_mem_latLoc <;> assumption)
end _root_.GlobalTheory.T
