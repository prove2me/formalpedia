-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PreFamExt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:06:30.630522+00:00
-- url     : https://prove2.me/submissions/7b4fb301-242d-425e-b67b-7128cfa30778

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_42.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBaseChangeLargerRingHoldsStatement
import Definitions.hex_98.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerLiftOfEmbedding
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_90.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentGenericFibre
import Theorems.hex_dc.hex_00.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_bcMap_smul__1cff4eb1dd7b
import Theorems.hex_0b.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_mseg_map
import Theorems.hex_c3.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_map_mem_chartRing
import Theorems.hex_49.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_isLatFamily_span
import Theorems.hex_46.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_base_bc
import Theorems.hex_67.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_test_bc
import Theorems.hex_9d.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Num_teichmuller_lift_of_embedding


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
namespace GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [CharZero Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (d : ℕ), IsModelOver (pointIdeal O y) d → IsIntegrallyClosedIn O Ω → ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [IsLocalHom (algebraMap O O')] [Algebra.IsAlgebraic O O'] (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω'] [IsScalarTower O O' Ω'] [IsScalarTower O Ω Ω'], Function.Injective (algebraMap O' Ω') → ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p] (ζ : O'), IsPrimitiveRoot ζ (Fintype.card F - 1) → ∀ (n : ℕ) (Sg : Type) (r s : Sg → ℕ) (w : O) (σ : Sg → F →+* IsLocalRing.ResidueField O) (φ : Equiv.Perm Sg) (Df : (∀ k, J k) → LieLatticeData Ω F n Sg r s), IsPreFamily O y p w σ φ Df → ∃ (χ : Sg → F → O') (Df' : (∀ k, J k) → LieLatticeData Ω' F n Sg r s), IsLatticeFamily O' (fun v => algebraMap Ω Ω' (y v)) p (algebraMap O O' w) χ φ Df' ∧ ∀ c, mseg y c ≠ 0 → ∀ τ, (Df' c).lie τ = spanOver (chartRing O' (mseg (fun v => algebraMap Ω Ω' (y v))) c) (bcMap Ω Ω' _ '' (Df c).lie τ) ∧ (Df' c).W τ = spanOver (chartRing O' (mseg (fun v => algebraMap Ω Ω' (y v))) c) (bcMap Ω Ω' _ '' (Df c).W τ) ∧ (Df' c).om τ = spanOver (chartRing O' (mseg (fun v => algebraMap Ω Ω' (y v))) c) (bcMap Ω Ω' _ '' (Df c).om τ) ∧ (Df' c).omHT τ = spanOver (chartRing O' (mseg (fun v => algebraMap Ω Ω' (y v))) c) (bcMap Ω Ω' _ '' (Df c).omHT τ) := by
  intro O _ _ _ Ω _ _ _ K _ _ J _ y d hmod hint O' _ _ _ _ _ _ Ω' _ _ _ _ _ _ hinj F _ _ p _ _ ζ hζ n Sg r s w σ φ Df hpre
  have hne : ∀ c, mseg (fun v => algebraMap Ω Ω' (y v)) c ≠ 0 → mseg y c ≠ 0 :=
    fun c hc h0 => hc (by rw [mseg_map, h0, map_zero])
  obtain ⟨hp0, ⟨u, hu, hwu⟩, hpn⟩ := hpre.char
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpΩ : (p : Ω) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hp0' : (p : O') ≠ 0 := by
    intro h0
    have h1 : algebraMap Ω Ω' (p : Ω) = 0 := by
      rw [map_natCast, ← map_natCast (algebraMap O' Ω'), h0, map_zero]
    exact hpΩ ((map_eq_zero _).1 h1)
  have hpn' : ¬ IsUnit (p : O') := by
    intro h
    rw [← map_natCast (algebraMap O O')] at h
    exact hpn (isUnit_of_map_unit (algebraMap O O') _ h)

  have hex : ∀ τ, ∃ χ : F →*₀ O', ∀ a, IsLocalRing.residue O' (χ a) =
      ((IsLocalRing.ResidueField.map (algebraMap O O')).comp (σ τ)) a := fun τ =>
    (teichmuller_lift_of_embedding O' F p ζ hζ _).1.exists
  choose χ₀ hχ₀ using hex
  refine ⟨fun τ a => χ₀ τ a, fun c => (Df c).bc
    ((chartRing O' (mseg fun v => algebraMap Ω Ω' (y v)) c).restrictScalars O), ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun c _ τ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact isLatFamily_span y _ (fun a v => bcMap_smul' a v) hpre.famM
  · intro τ
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpre.fam τ
    exact ⟨isLatFamily_span y _ (fun a v => bcMap_smul' a v) h1,
      isLatFamily_span y _ (fun a v => bcMap_smul' a v) h2,
      isLatFamily_span y _ (fun a v => bcMap_smul' a v) h3,
      isLatFamily_span y _ (fun a v => bcMap_smul' a v) h4,
      isLatFamily_span y _ (fun a v => Prod.ext (bcMap_smul' a v.1) (bcMap_smul' a v.2)) h5,
      isLatFamily_span y _ (fun a v => Prod.ext (bcMap_smul' a v.1) (bcMap_smul' a v.2)) h6,
      isLatFamily_span y _ (fun a v => Prod.ext (bcMap_smul' a v.1) (bcMap_smul' a v.2)) h7⟩
  · refine ⟨hp0', ⟨algebraMap O O' u, hu.map _, ?_⟩, hpn', zero_ne_one, fun τ => ⟨map_zero _, map_one _⟩⟩
    rw [← map_pow, hwu, map_mul, map_natCast]
  · intro c hc
    exact base_bc (Df c) _ _ (fun a ha => map_mem_chartRing y c ha) hp2 hpΩ w hu hwu (hpre.base c (hne c hc))
  · intro c hc
    exact test_bc (Df c) _ _ (fun a ha => map_mem_chartRing y c ha) hp0' hpn' σ χ₀ hχ₀ φ w
      (hpre.test c (hne c hc))
end GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
