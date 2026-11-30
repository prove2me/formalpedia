-- Prove2me | solution 1 for PositivityTheory.Xgn.test_character_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:58:51.481112+00:00
-- url     : https://prove2.me/submissions/14d96378-0aa7-4869-b94e-570e870ad1e4

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_f3.hex_d7.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestCharacterExists
import Theorems.hex_6f.hex_e5.Thm_PositivityTheory_Xgn_TestCharacter_overC
import Theorems.hex_5b.hex_e8.Thm_PositivityTheory_Xgn_TestCharacter_inj_loc
import Theorems.hex_92.hex_21.Thm_PositivityTheory_Xgn_TestCharacter_exists_lift
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O₀ : Type) [CommRing O₀] (β : O₀ →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] [DecidableEq K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (d : ℕ), IsArithVar (mCoordIdeal y) (d + 1) → 0 < D.p + D.q → ∀ (p : ℕ) [Fact p.Prime], p ∈ S → HT.HTFree 𝔐 p → p ≠ 2 → ¬ (p : ℤ) ∣ NumberField.discr E → ∀ (b : ∀ t, Fin (labelRk D t) → 𝔐.Li), (∀ t, LinearIndependent Ω (b t) ∧ Submodule.span Ω (Set.range (b t)) = 𝔐.Vgen t) → ∀ φ : Equiv.Perm (CMType H ⊕ CMType H), IsFrobLabels c p φ → ∀ (A : Type) [CommRing A] [Algebra A Ω] [IsIntegralClosure A ℤ Ω] (m : Ideal A) [m.IsPrime], (p : A) ∈ m → ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra A O] [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω], ∀ (t₀ : CMType H ⊕ CMType H) (Sg : Type) [Fintype Sg] (e : Sg → CMType H ⊕ CMType H) (φ' : Equiv.Perm Sg) (F : Type) [Field F] [Fintype F] [CharP F p] (pq : (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}) →+* F) (sc : F →+ (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)})) (w : O) (σ : Sg → F →+* IsLocalRing.ResidueField O), IsOrbit O 𝔐 p φ t₀ e φ' pq w σ → IsSec pq sc → ∀ (G : GenTors 𝔐 p) (c' : ∀ k, J k), mseg y c' ≠ 0 → ∀ (P : ChartPack G O c') (i : ∀ τ, (Fin (labelRk D (e τ)) → Ω) →ₗ[Ω] (Fin (D.p + D.q) → Ω)), (∀ τ : Sg, SeqHyp (CR O y c') (algebraMap O Ω w) (coordLat O y (𝔐.HT p (e τ)) (b (e τ)) c') (dotDual (CR O y c') (coordLat O y (𝔐.HT p (e τ).swap) (b (e τ).swap) c')) (i τ) (qMap P (b (e τ).swap)) ∧ ∀ σE : E →+* Ω, (∀ a : 𝓞 E, σE (a : E) = 𝔐.emb (e τ) a) → DualSeq P σE (𝔐.R p - 2) (coordLat O y (𝔐.HT p (e τ)) (b (e τ)) c') (b (e τ)) (i τ)) → (chartD e b pq sc w P i).Base (CR O y c') p (algebraMap O Ω w) → ∀ (C : Type) [Field C] [Algebra O C] [Algebra Ω C] [IsScalarTower O Ω C] (RC : Subalgebra O C), IsTestPt p (CR O y c') RC → ∀ χ : Sg → F →*₀ C, (∀ τ a (o : O), IsLocalRing.residue O o = σ τ a → χ τ a - algebraMap O C o ∈ RC ∧ ∀ u ∈ RC, u * (χ τ a - algebraMap O C o) ≠ 1) → ∃ (σ' : MulChar F RC) (ee : Sg → ℕ), GlobalTheory.CompanionTheory.Ar.GR.IsFund p σ' ∧ (∀ τ a, χ τ a = ((σ' ^ p ^ ee τ) a : RC)) ∧ ∀ τ, σ' ^ p ^ ee (φ' τ) = σ' ^ p ^ (ee τ + 1) := by
  intro E _ _ _ H D l Xo c O₀ _ β Y S Ω _ K _ _ J _ y 𝔐 d _ _ p _ _ _ _ _ b _ φ hφ A _ _ _ m _ _ O _ _ _ _ _ _ _ t₀ Sg _ e φ' F
    _ _ _ pq sc w σ hO _ G c' _ P i _ _ C _ _ _ _ RC hT χ hχ
  obtain ⟨⟨τ₀, -⟩, -, he, hsurj, hσ, -, ⟨-, -, hpO⟩, -⟩ := hO
  obtain ⟨-, ⟨v, hv, hvp⟩, -⟩ := hT
  refine PositivityTheory.Xgn.TestCharacter.overC p RC v hv hvp τ₀ φ' σ χ hχ fun τ a => ?_
  have hinj := PositivityTheory.Xgn.TestCharacter.inj_loc (Ω := Ω) (O := O) m
  obtain ⟨g₀, hg₀⟩ := PositivityTheory.Xgn.TestCharacter.exists_lift (A := A)
    (𝔐.cst.comp (algebraMap (𝓞 c.F) c.F))
  let g : 𝓞 c.F →+* O := (algebraMap A O).comp g₀
  have hg : ∀ t, algebraMap O Ω (g t) = 𝔐.cst (t : c.F) := fun t => by
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hg₀]; rfl
  obtain ⟨a, rfl⟩ := hsurj a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hint : ∀ s, IsIntegral ℤ (labelEmb c s a) := fun s =>
    (Algebra.IsIntegral.isIntegral (R := ℤ) a).map (labelEmb c s).toIntAlgHom
  obtain ⟨o₁, h₁, h₁'⟩ := hσ (φ' τ) a
  obtain ⟨o₂, h₂, h₂'⟩ := hσ τ a
  obtain ⟨u₁, hu₁⟩ : ∃ u : 𝓞 c.F, (u : c.F) = labelEmb c (φ (e τ)) a := ⟨⟨_, hint (φ (e τ))⟩, rfl⟩
  obtain ⟨u₂, hu₂⟩ : ∃ u : 𝓞 c.F, (u : c.F) = labelEmb c (e τ) a := ⟨⟨_, hint (e τ)⟩, rfl⟩
  have hn := hφ ((IsLocalRing.maximalIdeal O).comap g) (Ideal.comap_isPrime _ _)
    (by rw [Ideal.mem_comap, map_natCast]; exact hpO) (e τ) a u₁ u₂ hu₁ hu₂
  have e₁ : g u₁ = o₁ := hinj (by rw [hg, h₁, he, hu₁]; rfl)
  have e₂ : g u₂ = o₂ := hinj (by rw [hg, h₂, hu₂]; rfl)
  rw [Ideal.mem_comap, map_sub, map_pow, e₁, e₂, ← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, sub_eq_zero] at hn
  rw [← h₁', ← h₂', hn]
end PositivityTheory.Xgn
