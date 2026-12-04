-- Prove2me | solution 1 for GlobalTheory.FieldPair.kltAt_iff_klt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:24:03.569724+00:00
-- url     : https://prove2.me/submissions/39ac5109-f872-4be6-9ace-8262ec8dee9b

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Theorems.hex_03.hex_74.Thm_GlobalTheory_FieldPair_Place_IsFormOrd_ne_zero
import Theorems.hex_de.hex_8d.Thm_GlobalTheory_FieldPair_disc_placeEquiv
import Theorems.hex_7a.hex_da.Thm_GlobalTheory_FieldPair_kltAt_iff_exists_klt
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_af.hex_b1.Thm_GlobalTheory_Discrepancy_IsLogEqn_kltAt_iff
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair
variable {k K : Type} [Field k] [Field K]
attribute [instance] Place.dvr
variable {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k} {n : ℕ}
namespace GlobalTheory.FieldPair
theorem _root_.solution [PerfectField k] [LocallyOfFiniteType p] [IsLocallyNoetherian X]
    [GlobalTheory.IsNormalScheme X] (hn : topologicalKrullDim X = n) {Δ : X → ℚ} {x : X}
    {η : RatForms p n} {m : ℕ} {g : X.functionFieldˣ} (hη : η ≠ 0) (hm : 0 < m)
    (h : IsLogEqn p Δ η x m g) : KltAt p n Δ x ↔
      Klt (Cartier.constFn p) n (locRing x) η
        (Finsupp.single (g : X.functionField) (1 / (m : ℚ))) := by
  refine ⟨fun h' => ⟨hη, Finsupp.single_eq_of_ne g.ne_zero.symm, fun E hE => ?_⟩,
    fun h' => (kltAt_iff_exists_klt Δ x).2 ⟨η, m, g, hm, h, h'⟩⟩
  obtain ⟨E, rfl⟩ := (placeEquiv p).surjective E
  rw [disc_placeEquiv]
  exact (h.kltAt_iff hn hη hm).1 h' E hE
end GlobalTheory.FieldPair
