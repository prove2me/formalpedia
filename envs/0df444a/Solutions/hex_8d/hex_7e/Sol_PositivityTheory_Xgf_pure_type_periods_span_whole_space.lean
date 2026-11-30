-- Prove2me | solution 1 for PositivityTheory.Xgf.pure_type_periods_span_whole_space
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:24:51.049218+00:00
-- url     : https://prove2.me/submissions/c619e05d-a175-439a-8f07-3fab6dee1e1a

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_c5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPureVectorsPeriodsSpan
import Definitions.hex_e3.hex_66.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GPureSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf
namespace PositivityTheory.Xgf
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {g : ℕ}
    {ty : Fin g → (E →+* ℂ)} {P : D.La →+ (Fin g → ℂ)} (hP : IsPeriod D ty P) {n : ℕ} (hn : 0 < n)
    (h : ∀ y : D.La, ∃ a ∈ PureType.lat hP (sgnRt H true), ∃ b ∈ PureType.lat hP (sgnRt H false), n • y = a + b) :
    Submodule.span ℂ {v : Fin g → ℂ | ∃ (bo : Bool) (a : PureType.lat hP (sgnRt H bo)), P a = v} = ⊤ := by
  classical
  set S := {v : Fin g → ℂ | ∃ (bo : Bool) (a : PureType.lat hP (sgnRt H bo)), P a = v} with hS
  have hsub : Set.range P ⊆ (Submodule.span ℂ S : Set (Fin g → ℂ)) := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := h y
    have h1 : P a ∈ Submodule.span ℂ S := Submodule.subset_span ⟨true, ⟨a, ha⟩, rfl⟩
    have h2 : P b ∈ Submodule.span ℂ S := Submodule.subset_span ⟨false, ⟨b, hb⟩, rfl⟩
    have h3 : (n : ℂ) • P y = P a + P b := by
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, hab, map_add]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have h4 : P y = (n : ℂ)⁻¹ • (P a + P b) := by
      rw [← h3, smul_smul, inv_mul_cancel₀ hn', one_smul]
    rw [SetLike.mem_coe, h4]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 h2)
  have hR := hP.2.2.2.1
  rw [eq_top_iff]
  rintro z -
  have hz : z ∈ Submodule.span ℝ (Set.range P) := by rw [hR]; trivial
  have hle : Submodule.span ℝ (Set.range P) ≤ (Submodule.span ℂ S).restrictScalars ℝ :=
    Submodule.span_le.mpr hsub
  exact hle hz
end PositivityTheory.Xgf
