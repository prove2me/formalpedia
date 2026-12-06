-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HF.generic_torsion
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:32:45.719734+00:00
-- url     : https://prove2.me/submissions/2fb4ae27-3cc1-4ada-aff3-f020e9b8d732

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_22.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenericWeilPairing
import Definitions.hex_50.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TateIsoPullbackEquiv
import Definitions.hex_c8.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModuleModNBasisStatement
import Definitions.hex_b8.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveRootHodgeCpt
import Theorems.hex_d5.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_HF_fullTorsion_push
import Theorems.hex_f1.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_HF_genWeil_move
import Theorems.hex_80.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_HF_torsion_of_tate
import Theorems.hex_d6.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_genWeil_of_obj
import Theorems.hex_22.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_spMap_comp_of
import Theorems.hex_0f.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_XR_tateIsoAt_move
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HF
theorem solution : Out.WeilSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (y₀ : Sp Ω ⟶ Xo.XF c) (p : ℕ) (ζ : Ωˣ), p ∈ S → 𝔐.ξ ≫ 𝔐.f = y₀ ≫ Y.j → IsPrimitiveRoot ζ (p ^ 𝔐.R p) → ∃ (τ : (Fin (D.p + D.q) → 𝓞 E) → (Over.mk 𝔐.ξ ⟶ 𝔐.t.G)) (ew : (Over.mk 𝔐.ξ ⟶ 𝔐.t.G) → (Over.mk 𝔐.ξ ⟶ 𝔐.t.G) → Ωˣ) (e : (Fin (D.p + D.q) → 𝓞 E) →+ (Fin (D.p + D.q) → 𝓞 E) →+ ZMod (p ^ 𝔐.R p)), (∀ x x', τ (x + x') = τ x * τ x') ∧ (∀ (a : 𝓞 E) x, τ (a • x) = τ x ≫ 𝔐.t.act.act a) ∧ (∀ g, g ^ (p ^ 𝔐.R p) = 1 ↔ ∃ x, τ x = g) ∧ GenWeil 𝔐.t.G 𝔐.t.PP.L 𝔐.ξ (p ^ 𝔐.R p) ew ∧ (∀ x x', ew (τ x) (τ x') = ζ ^ (e x x').val) ∧ (∀ x, e x x = 0) ∧ (∀ (a : 𝓞 E) x x', e (a • x) x' = e x (RingOfIntegers.mapRingEquiv (HT.cmConj E) a • x')) ∧ (∀ φ : (Fin (D.p + D.q) → 𝓞 E) →+ ZMod (p ^ 𝔐.R p), ∃ x, e x = φ) ∧ ∀ x, e x = 0 → ∃ x', x = (p ^ 𝔐.R p) • x' := by
  intro hW E _ _ _ H D l Xo c Y S Ω _ _ K _ J _ y 𝔐 y₀ p ζ hp hξ hζ
  have hN0 : 0 < p ^ 𝔐.R p := pow_pos (𝔐.S_prime p hp).pos _
  have hFT0 : FullTorsion Y.t.G (y₀ ≫ Y.j) (p ^ 𝔐.R p) :=
    fullTorsion_push Y.t 𝔐.t 𝔐.f 𝔐.m 𝔐.ξ _ hξ.symm _ (𝔐.tors p hp)
  have hζΩ : IsPrimitiveRoot (ζ : Ω) (p ^ 𝔐.R p) := hζ.map_of_injective (f := Units.coeHom Ω) Units.val_injective
  obtain ⟨e₀, he₀⟩ := WeilObj.genWeil_of_obj hW E H D l (KA l) (baseKA l) (Xo.XF c) Y.X _ Y.oF Y.t Y.j Y.m Ω y₀
    (p ^ 𝔐.R p) hN0 hFT0 ⟨ζ, hζΩ⟩
  obtain ⟨ew, hew⟩ := genWeil_move Y.t 𝔐.t 𝔐.f 𝔐.m 𝔐.ξ (y₀ ≫ Y.j) hξ.symm _ e₀ he₀
  let iK : Ω →+* AlgebraicClosure Ω := algebraMap Ω (AlgebraicClosure Ω)
  have hI : Nonempty (XR.TateIsoAt D 𝔐.t (spMap iK ≫ 𝔐.ξ)) := by
    let s₀ := pullback.fst Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom) ≫ Xo.s
    let β₀ : KA l →+* Ω := (Spec.preimage (y₀ ≫ s₀)).hom
    have h1 : spMap β₀ = y₀ ≫ s₀ := by
      simp only [β₀, spMap, CommRingCat.ofHom_hom, Spec.map_preimage]
    have hβ : (spMap iK ≫ y₀) ≫ s₀ = spMap (iK.comp β₀) := by
      rw [Category.assoc, WeilObj.spMap_comp_of, h1]
    obtain ⟨-, I₀, -, -, -⟩ := Y.oF.geom (AlgebraicClosure Ω) (spMap iK ≫ y₀) (iK.comp β₀) hβ
    obtain ⟨I₁, -, -⟩ := (XR.tateIsoAt_move E H D Y.X (Xo.XF c) Y.t Y.oF.t Y.j Y.m (AlgebraicClosure Ω)
      (spMap iK ≫ y₀) (spMap iK ≫ y₀ ≫ Y.j) (Category.assoc _ _ _).symm).2 I₀
    obtain ⟨I, -, -⟩ := (XR.tateIsoAt_move E H D Y.X 𝔐.X Y.t 𝔐.t 𝔐.f 𝔐.m (AlgebraicClosure Ω)
      (spMap iK ≫ 𝔐.ξ) (spMap iK ≫ y₀ ≫ Y.j) (by rw [Category.assoc, hξ])).1 I₁
    exact ⟨I⟩
  obtain ⟨I⟩ := hI
  obtain ⟨τ, e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := torsion_of_tate H D 𝔐.t 𝔐.ξ _ hN0 ζ hζ (AlgebraicClosure Ω) iK I
    (𝔐.tors p hp) ew hew
  exact ⟨τ, ew, e, h1, h2, h3, hew, h4, h5, h6, h7, h8⟩
