-- Prove2me | solution 1 for PositivityTheory.HtPt.Gd.chart_comp_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:27:49.70445+00:00
-- url     : https://prove2.me/submissions/8c63d739-a81d-4c10-b607-f4a008d8bc1f

import Definitions.hex_1f.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdChart
import Definitions.hex_71.hex_9d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcIncl
import Definitions.hex_de.hex_bf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcDescend
import Definitions.hex_79.hex_64.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RedOmHTBc
import Definitions.hex_b4.hex_c0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdChartFin
import Theorems.hex_50.hex_ae.Thm_PositivityTheory_HtPt_Gb_red_omHT_bc
import Theorems.hex_44.hex_93.Thm_PositivityTheory_HtPt_Gc_test_descend
import Theorems.hex_74.hex_76.Thm_PositivityTheory_HtPt_Gc_test_div
import Theorems.hex_03.hex_8b.Thm_PositivityTheory_HtPt_Gd_chart_comp_zero_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gd
namespace PositivityTheory.HtPt.Gd
theorem _root_.solution : ∀ (A K : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K] [CharZero K] (E : Type) [Field E] [NumberField E] (c : E ≃+* E) (hc : ∀ x, c (c x) = x) (p R N : ℕ) [Fact p.Prime] (Ω : Type) [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω] (D : HTChart A K c p R N Ω) (κ : A) (σ : E →+* K) (d d' : A) (m : ℕ) (i : Module.Dual A (D.omHT (σ.comp c.toRingHom)) →ₗ[A] (Fin N → A)), κ * (p : A) ^ m ∣ (p : A) ^ R → GeneratesDiff σ d → GeneratesDiff (σ.comp c.toRingHom) d' → (∀ x ∈ D.om, κ • x ∈ D.om') → Module.Projective A (D.omHT σ) → Module.Projective A (D.omHT (σ.comp c.toRingHom)) → D.HasTestPoints κ → D.IsDualMap σ d m i → ∀ w, ∃ y ∈ D.omHT σ, D.q σ (i w) = ((p : A) ^ m) • y :=
  chart_comp_zero_of @PositivityTheory.HtPt.Gc.test_div @PositivityTheory.HtPt.Gc.test_descend @PositivityTheory.HtPt.Gb.red_omHT_bc
end PositivityTheory.HtPt.Gd
