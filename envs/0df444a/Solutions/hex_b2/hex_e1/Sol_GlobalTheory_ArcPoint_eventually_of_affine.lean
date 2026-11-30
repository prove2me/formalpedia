-- Prove2me | solution 1 for GlobalTheory.ArcPoint.eventually_of_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:55:58.941127+00:00
-- url     : https://prove2.me/submissions/02d01a96-7013-41b3-8474-bf765261f516

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ChartCoordinatesHasSum
import Theorems.hex_26.hex_f6.Thm_GlobalTheory_ArcPoint_eventually_ne_zero
import Theorems.hex_e4.hex_64.Thm_GlobalTheory_ArcPoint_eventually_of_mul
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Conv GlobalTheory.Points
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.ArcPoint
theorem _root_.solution {Z : Scheme.{0}} (y : Sp ℂ⸨X⸩ ⟶ Z) (z : ℂ → (Sp ℂ ⟶ Z))
    {U : Z.Opens} (hU : IsAffineOpen U) (hy : ⊤ ≤ y ⁻¹ᵁ U) (hz : ∀ᶠ w in upI, ⊤ ≤ z w ⁻¹ᵁ U)
    (hf : ∀ f : Γ(Z, U), ∀ᶠ w in upI, (valR y U f, valR (z w) U f) ∈ sumRing w)
    {V : Z.Opens} (hV : ⊤ ≤ y ⁻¹ᵁ V) :
    (∀ᶠ w in upI, ⊤ ≤ z w ⁻¹ᵁ V) ∧
      ∀ f : Γ(Z, V), ∀ᶠ w in upI, (valR y V f, valR (z w) V f) ∈ sumRing w := by
  let p : PrimeSpectrum ℂ⸨X⸩ := default
  obtain ⟨h, hle, hp⟩ := hU.exists_basicOpen_le (V := V) ⟨y p, hV (x := p) trivial⟩
    (hy (x := p) trivial)
  have hyh : ⊤ ≤ y ⁻¹ᵁ Z.basicOpen h := by
    intro q _
    obtain rfl : q = p := Subsingleton.elim (α := PrimeSpectrum ℂ⸨X⸩) _ _
    exact hp
  have h0 : valR y U h ≠ 0 := ((le_preimage_basicOpen_iff y hy h).1 hyh).ne_zero
  have hzh : ∀ᶠ w in upI, ⊤ ≤ z w ⁻¹ᵁ Z.basicOpen h := by
    filter_upwards [hz, eventually_ne_zero (hf h) h0] with w h1 h2
    exact (le_preimage_basicOpen_iff _ h1 h).2 h2.isUnit
  refine ⟨hzh.mono fun w hw => le_preimage_mono _ hle hw, fun f => ?_⟩
  haveI := hU.isLocalization_basicOpen h
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj h ((Z.presheaf.map (homOfLE hle).op).hom f)
  have hb' : (Z.presheaf.map (homOfLE hle).op).hom f *
      (Z.presheaf.map (homOfLE (Z.basicOpen_le h)).op).hom h ^ n =
      (Z.presheaf.map (homOfLE (Z.basicOpen_le h)).op).hom b := hb
  have key : ∀ {C : Type} [CommRing C] (x : Sp C ⟶ Z), ⊤ ≤ x ⁻¹ᵁ Z.basicOpen h →
      valR x V f * valR x U h ^ n = valR x U b := by
    intro C _ x hx
    rw [← valR_res x hle hx, ← valR_res x (Z.basicOpen_le h) hx, ← valR_res x (Z.basicOpen_le h) hx,
      ← valR_pow x _ hx, ← valR_mul x _ hx, hb']
  refine eventually_of_mul (t := valR y U h ^ n) (u := fun w => valR (z w) U h ^ n) ?_ ?_
    (pow_ne_zero n h0)
  · filter_upwards [hzh, hf b] with w h1 h2
    rwa [key y hyh, key _ h1]
  · filter_upwards [hf h] with w h1 using pow_mem h1 n
end GlobalTheory.ArcPoint
