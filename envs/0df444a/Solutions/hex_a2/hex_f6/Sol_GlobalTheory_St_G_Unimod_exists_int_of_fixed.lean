-- Prove2me | solution 1 for GlobalTheory.St.G.Unimod.exists_int_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:40:02.057684+00:00
-- url     : https://prove2.me/submissions/575276f5-23d7-4e56-9134-651d370dbd05

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqTransposeMulMapOfIdempotent
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Definitions.hex_da.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalUnitaryOfSelfDualAtPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Unimod
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
variable (σ : E →ₐ[F] E)
omit [NumberField F] [NumberField E]
namespace GlobalTheory.St.G.Unimod
theorem _root_.solution (hfix : ∀ x, σ x = x → x ∈ (algebraMap F E).range) {x : E}
    (hx : IsIntegral ℤ x) (h : σ x = x) : ∃ s : 𝓞 F, algebraMap F E (s : F) = x := by
  obtain ⟨a, rfl⟩ := hfix x h
  exact ⟨⟨a, (isIntegral_algHom_iff (algebraMap F E).toIntAlgHom (algebraMap F E).injective).1 hx⟩,
    rfl⟩
end GlobalTheory.St.G.Unimod
