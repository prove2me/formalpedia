-- Prove2me | solution 1 for PositivityTheory.HtPt.Mg.level_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:48:08.035277+00:00
-- url     : https://prove2.me/submissions/53057ea5-6587-429e-a27f-e7040a4185e6

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_9a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HostGeneratorPowFourTraceNormModEight
import Definitions.hex_ef.hex_dd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MgLevel
import Theorems.hex_11.hex_b3.Thm_PositivityTheory_HtPt_Mg_full_desc
import Theorems.hex_3d.hex_4a.Thm_PositivityTheory_HtPt_Mg_level_props
import Theorems.hex_73.hex_0e.Thm_PositivityTheory_HtPt_Mg_finrank_La

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {X : Scheme.{0}}
  {t : SAB H X} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {N : ℕ} {z : Ωˣ} {ev : D.La → (Over.mk ξ ⟶ t.G)}
namespace PositivityTheory.HtPt.Mg
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H), ∀ (X : Scheme.{0}) (t : SAB H X) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (N : ℕ), 0 < N → ∀ (z : Ωˣ) (ev : D.La → (Over.mk ξ ⟶ t.G)), IsFullLevelAt D t ξ N z ev → ∃ τ : Multiplicative (D.La ⧸ LinearMap.range (N • (LinearMap.id : D.La →ₗ[𝓞 E] D.La))) →* (Over.mk ξ ⟶ t.G), Function.Injective τ ∧ (∀ a : D.La, τ (Multiplicative.ofAdd (Submodule.Quotient.mk a)) = ev a) ∧ (∀ s, τ s ^ N = 1) ∧ (∀ (k : Type) [Field k] (i : Ω →+* k) (g : Over.mk (spMap i ≫ ξ) ⟶ t.G), g ^ N = 1 → ∃ s, g.left = spMap i ≫ (τ s).left) ∧ Nat.card (D.La ⧸ LinearMap.range (N • (LinearMap.id : D.La →ₗ[𝓞 E] D.La))) = N ^ (Module.finrank ℚ E * (D.p + D.q)) := by
  intro E _ _ _ H D X t Ω _ ξ N hN z ev h
  obtain ⟨-, hadd, -, hker, honto, -, -⟩ := level_props E H D X t Ω ξ N hN z ev h
  let R := LinearMap.range (N • (LinearMap.id : D.La →ₗ[𝓞 E] D.La))
  have hR : ∀ a, a ∈ R ↔ ∃ b, a = N • b := fun a => ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩
  have hq : ∀ a b, ev a = ev b ↔ (Submodule.Quotient.mk a : D.La ⧸ R) = Submodule.Quotient.mk b := fun a b => by
    have e : ev a = ev (a - b) * ev b := by rw [← hadd, sub_add_cancel]
    rw [Submodule.Quotient.eq, e, mul_eq_right, hker, hR]
  choose s hs using Submodule.Quotient.mk_surjective R
  have hs' : ∀ a, ev (s (Submodule.Quotient.mk a)) = ev a := fun a => (hq _ _).2 (hs _)
  let τ : Multiplicative (D.La ⧸ R) →* (Over.mk ξ ⟶ t.G) := MonoidHom.mk' (fun y => ev (s y.toAdd)) (fun y y' => by
    rw [← hadd, hq, hs, Submodule.Quotient.mk_add, hs, hs, toAdd_mul])
  refine ⟨τ, fun y y' e => ?_, fun a => hs' a, fun y => (honto _).2 ⟨_, rfl⟩, fun k _ i g hg => ?_, ?_⟩
  · have e' := (hq _ _).1 e
    rw [hs, hs] at e'
    exact Multiplicative.toAdd.injective e'
  · obtain ⟨a, ha⟩ := full_desc hN h k i g hg
    refine ⟨Multiplicative.ofAdd (Submodule.Quotient.mk a), ?_⟩
    rw [ha, ← hs' a]
    rfl
  · obtain ⟨h1, h2, h3⟩ := finrank_La D
    rw [← h3, ← AddSubgroup.index_range_nsmul D.La N]
    have e : R.toAddSubgroup = (nsmulAddMonoidHom (α := D.La) N).range := by
      ext a
      exact ⟨fun ⟨b, hb⟩ => ⟨b, hb⟩, fun ⟨b, hb⟩ => ⟨b, hb⟩⟩
    rw [← e]
    rfl
end PositivityTheory.HtPt.Mg
