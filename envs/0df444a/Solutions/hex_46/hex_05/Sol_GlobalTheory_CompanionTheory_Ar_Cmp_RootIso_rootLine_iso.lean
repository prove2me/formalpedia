-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.RootIso.rootLine_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:20:29.685218+00:00
-- url     : https://prove2.me/submissions/7058e838-1a40-4740-889e-39c1a67dbe12

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_21.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DegreeLatticeQuotientFormsStatement
import Definitions.hex_64.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagVectorBundleTransportStatement
import Definitions.hex_be.hex_80.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionNormIsomorphicLinesStatement
import Definitions.hex_ea.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptIsoCompare
import Theorems.hex_aa.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_core
import Theorems.hex_8e.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_LineDefect_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi HodgeCpt
namespace GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O O' : Type) [CommRing O] [CommRing O'] (β : O →+* c.F) (β' : O' →+* c.F) (Y : Model Xo c β) (Y' : Model Xo c β') (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (y : (Σ k, ι k) → Ω) (A : HodgeCpt Y S y) (A' : HodgeCpt Y' S y) (e : A'.X ≅ A.X) (φ : A.Li ≃ₗ[Ω] A'.Li) (Fl : A.Flag) (Fl' : A'.Flag) (τ τ' : CMType H) (i : Fin (D.p + D.q)) (e₀ e₀' : Ω) (L L' : HermLine ι), Birational y → A'.ξ ≫ e.hom = A.ξ → (∀ (q : Cpt A'.ξ) (h : genPt A.ξ ⤳ e.hom q.1) (v : A.Li), (v ∈ A.V (.inl τ) ⟨e.hom q.1, h⟩ ↔ φ v ∈ A'.V (.inl τ') q) ∧ (v ∈ A.V (.inr τ) ⟨e.hom q.1, h⟩ ↔ φ v ∈ A'.V (.inr τ') q)) → (∀ k, (flagStep Ω (Fl.b (.inl τ)) k).map (φ : A.Li →ₗ[Ω] A'.Li) = flagStep Ω (Fl'.b (.inl τ')) k ∧ (flagStep Ω (Fl.b (.inr τ)) k).map (φ : A.Li →ₗ[Ω] A'.Li) = flagStep Ω (Fl'.b (.inr τ')) k) → (∀ z : Sp ℂ ⟶ A'.X, (A'.Interior z ↔ A.Interior (z ≫ e.hom)) ∧ (A'.Interior z → ∀ (r : ℕ) (b : Fin r → A.Li) (Γ : Matrix (Fin r) (Fin r) ℂ), A.M.GramAt A.t.PP.L (z ≫ e.hom) b Γ ↔ A'.M.GramAt A'.t.PP.L z (fun i => φ (b i)) Γ)) → (Fl.rootLat (τ, i)).IsDegOn Set.univ y L.a e₀ → (Fl'.rootLat (τ', i)).IsDegOn Set.univ y L'.a e₀' → Fl.IsHodgeLine (τ, i) e₀ L → Fl'.IsHodgeLine (τ', i) e₀' L' → (∀ (z : Sp ℂ ⟶ A.X), A.Interior z → ∀ s, ∃ (h : genPt A.ξ ⤳ centre z) (b : Fin (labelRk D s) → A.Li) (Γ : Matrix (Fin (labelRk D s)) (Fin (labelRk D s)) ℂ), (∀ k, flagStep Ω b k = flagStep Ω (Fl.b s) k) ∧ (A.V s).IsFrameAt b ⟨centre z, h⟩ ∧ A.M.GramAt A.t.PP.L z b Γ ∧ Γ.PosDef) → IsoLineOn (mCoordIdeal y) {w | ∃ z : Sp ℂ ⟶ A.X, CoordsAt A.ξ y z w ∧ A.Interior z} L L' := by
  intro E _ _ _ H D l Xo c O O' _ _ β β' Y Y' S Ω _ K _ ι _ y A A' e φ Fl Fl' τ τ' i e₀ e₀' L L' hB hξ hV hF hI hD hD'
    hH hH' hG
  have hind : ∀ s, LinearIndependent Ω (Fl'.b s) := by
    obtain ⟨_, _, _, _, _, h4, _⟩ := Fl'.generic
    exact h4
  unfold Flag.rootLat at hD hD'
  unfold Flag.IsHodgeLine at hH hH'
  by_cases hp : (i : ℕ) < D.p
  · have e1 : rootIdx D (τ, i) = ⟨.inl τ, ⟨i, hp⟩⟩ := by simp [rootIdx, hp]
    have e2 : rootIdx D (τ', i) = ⟨.inl τ', ⟨i, hp⟩⟩ := by simp [rootIdx, hp]
    have g1 : rootSgn D (τ, i) = 1 := by simp [rootSgn, hp]
    have g2 : rootSgn D (τ', i) = 1 := by simp [rootSgn, hp]
    rw [g1] at hD hH
    rw [g2] at hD' hH'
    generalize rootIdx D (τ, i) = q at hD hH e1
    generalize rootIdx D (τ', i) = q' at hD' hH' e2
    subst e1 e2
    exact core e hξ A.M A'.M A.t.PP.L A'.t.PP.L φ (A.V (.inl τ)) (A'.V (.inl τ')) (Fl.b (.inl τ)) (Fl'.b (.inl τ'))
      ⟨i, hp⟩ 1 (hind _) (Fl'.sub _) y L L' e₀ e₀' (fun z => A.Interior z) (fun z => A'.Interior z) A.tie hB
      (fun q h v => (hV q h v).1) (fun k => (hF k).1) (fun z => ⟨(hI z).1, fun h => (hI z).2 h _⟩) hD hD' hH hH'
      (fun z hz => hG z hz (.inl τ))
  · have hj : D.p + D.q - 1 - (i : ℕ) < D.q := by have := i.2; omega
    have e1 : rootIdx D (τ, i) = ⟨.inr τ, ⟨D.p + D.q - 1 - i, hj⟩⟩ := by simp [rootIdx, hp]
    have e2 : rootIdx D (τ', i) = ⟨.inr τ', ⟨D.p + D.q - 1 - i, hj⟩⟩ := by simp [rootIdx, hp]
    have g1 : rootSgn D (τ, i) = -1 := by simp [rootSgn, hp]
    have g2 : rootSgn D (τ', i) = -1 := by simp [rootSgn, hp]
    rw [g1] at hD hH
    rw [g2] at hD' hH'
    generalize rootIdx D (τ, i) = q at hD hH e1
    generalize rootIdx D (τ', i) = q' at hD' hH' e2
    subst e1 e2
    exact core e hξ A.M A'.M A.t.PP.L A'.t.PP.L φ (A.V (.inr τ)) (A'.V (.inr τ')) (Fl.b (.inr τ)) (Fl'.b (.inr τ'))
      ⟨D.p + D.q - 1 - i, hj⟩ (-1) (hind _) (Fl'.sub _) y L L' e₀ e₀' (fun z => A.Interior z)
      (fun z => A'.Interior z) A.tie hB (fun q h v => (hV q h v).2) (fun k => (hF k).2)
      (fun z => ⟨(hI z).1, fun h => (hI z).2 h _⟩) hD hD' hH hH' (fun z hz => hG z hz (.inr τ))
end GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
