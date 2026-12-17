-- Prove2me | solution 1 for GlobalTheory.TorRef.isPol_of_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:38:43.221697+00:00
-- url     : https://prove2.me/submissions/47d67564-3721-46a9-a100-072b8c62983c

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_59.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlueEffectiveCartierStatement
import Definitions.hex_18.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleOfLocalAffineCoverStatement
import Definitions.hex_c0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOpenImmersionStatement
import Definitions.hex_55.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationGlueCoverStatement
import Definitions.hex_33.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTwistedCoverStatement
import Definitions.hex_34.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOnCoverGlues
import Theorems.hex_7d.hex_b5.Thm_GlobalTheory_TorRef_exists_mem_range_chart
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a1.hex_9b.Thm_GlobalTheory_T_ample_of_local_affine_cover
import Theorems.hex_92.hex_47.Thm_GlobalTheory_T_glue_effective_cartier
import Theorems.hex_a2.hex_cd.Thm_GlobalTheory_T_polarization_glue_cover
import Theorems.hex_02.hex_18.Thm_GlobalTheory_T_polarization_open_immersion
import Theorems.hex_7d.hex_78.Thm_GlobalTheory_T_polarization_twisted_cover
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_28.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_projProper
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_65.hex_d8.Thm_ReciprocityTheory_PGsh_Up_FrobeniusGroupField_proj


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
theorem _root_.solution : PolMapSt → ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l : Level H} {Xo : Moduli D l} {c : Coeff l} {I : Type} [Finite I] {R : I → Type} [∀ i, CommRing (R i)]
    {a : I → 𝓞 c.F} {b : ∀ i, 𝓞 c.F →+* R i} {ω : ∀ i, R i →+* c.F} (Z : GMod Xo c) (C : ∀ i, Model Xo c (ω i))
    (u : ∀ i, (C i).X ⟶ Z.X) (φ : InvFun (𝓞 E)) (m : ℕ) (BD : ∀ i, EffCartierData (C i).X), IsTwInv H φ →
    IsCover (algebraMap (𝓞 c.F) c.F) R a b ω → (∀ i, IsChartOf Z (C i) (a i) (b i) (u i)) →
    (∀ i, IsPol φ m (C i) (BD i)) → ∃ BD' : EffCartierData Z.X, IsPol φ m Z BD' := by
  intro hPM E _ _ _ H D l Xo c I _ R _ a b ω Z C u φ m BD htw hC hu hP
  have hcov := exists_mem_range_chart Z C u hC hu
  have hoi : ∀ i, IsOpenImmersion (u i) := fun i => (hu i).1
  obtain ⟨DZ, hD⟩ := GlobalTheory.T.glue_effective_cartier u BD hoi hcov (GlobalTheory.T.polarization_twisted_cover hPM Z C u φ m BD htw hC hu hP)
  refine ⟨DZ, GlobalTheory.T.polarization_glue_cover Z C u φ DZ BD hoi (fun i => (hu i).2.2.2.1) (fun i => (hu i).2.2.2.2) hcov hD
    (fun i => (hP i).1), ?_⟩
  have hpr : IsProper Z.s := projProper _ _ _ Z.proj
  have hc : CompactSpace Z.X := QuasiCompact.compactSpace_of_compactSpace Z.s
  have hq : QuasiSeparatedSpace Z.X := quasiSeparatedSpace_of_quasiSeparated Z.s
  exact GlobalTheory.T.ample_of_local_affine_cover Z.s u a (polOf Z m DZ) hc hq hC.2.2 hoi (fun i => (hu i).2.2.1)
    (fun i => (GlobalTheory.T.polarization_open_immersion Z (C i) (u i) DZ (BD i) m (hoi i) (hu i).2.2.2.2 (hD i)).1 (hP i).2)
end GlobalTheory.TorRef
