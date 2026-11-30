-- Prove2me | solution 1 for GlobalTheory.SgInf.TruncNorm.inner_integral_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:26:19.503886+00:00
-- url     : https://prove2.me/submissions/017ad0d5-f5fe-4f2c-9aff-cc17d9a5fa06

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_92.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionalTwoSided
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_SgInf_TruncNorm_integrable_inner_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.TruncNorm
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Wp : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
variable {Wq : Type*} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
namespace GlobalTheory.SgInf.TruncNorm
theorem _root_.solution {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {F : α → H} {G : β → H} (hF : Integrable F μ) (hG : Integrable G ν) :
    ⟪∫ s, F s ∂μ, ∫ t, G t ∂ν⟫_ℂ = ∫ p, ⟪F p.1, G p.2⟫_ℂ ∂(μ.prod ν) := by
  rw [integral_prod _ (integrable_inner_prod hF hG)]
  simp_rw [integral_inner hG]
  rw [← inner_conj_symm, ← integral_inner hF, ← integral_conj]
  simp_rw [inner_conj_symm]
end GlobalTheory.SgInf.TruncNorm
