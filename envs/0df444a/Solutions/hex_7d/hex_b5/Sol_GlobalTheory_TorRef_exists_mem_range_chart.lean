-- Prove2me | solution 1 for GlobalTheory.TorRef.exists_mem_range_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:17:55.812909+00:00
-- url     : https://prove2.me/submissions/26fcadd0-d60c-4b2e-89fe-93b9b3fd1640

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_59.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlueEffectiveCartierStatement
import Definitions.hex_18.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleOfLocalAffineCoverStatement
import Definitions.hex_c0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOpenImmersionStatement
import Definitions.hex_55.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationGlueCoverStatement
import Definitions.hex_33.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTwistedCoverStatement
import Definitions.hex_34.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOnCoverGlues
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_90.hex_a5.Thm_GlobalTheory_FibreLinInd_top_le_iff
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l : Level H} {Xo : Moduli D l} {c : Coeff l} {I : Type} {R : I → Type} [∀ i, CommRing (R i)] {a : I → 𝓞 c.F}
    {b : ∀ i, 𝓞 c.F →+* R i} {ω : ∀ i, R i →+* c.F} (Z : GMod Xo c) (C : ∀ i, Model Xo c (ω i))
    (u : ∀ i, (C i).X ⟶ Z.X) (hC : IsCover (algebraMap (𝓞 c.F) c.F) R a b ω)
    (hu : ∀ i, IsChartOf Z (C i) (a i) (b i) (u i)) : ∀ x : Z.X, ∃ i, x ∈ Set.range (u i) := by
  intro x
  by_contra h
  push_neg at h
  have hle : Ideal.span (Set.range a) ≤ (Z.s x).asIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    by_contra hi
    apply h i
    rw [(hu i).2.2.1]
    exact hi
  rw [hC.2.2] at hle
  exact (Z.s x).isPrime.ne_top (top_le_iff.1 hle)
end GlobalTheory.TorRef
