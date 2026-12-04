-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerNI.ni_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:19:33.064644+00:00
-- url     : https://prove2.me/submissions/571385f6-3309-418c-be3d-40114120914d

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
import Definitions.hex_5a.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemSpanOfEtale
import Definitions.hex_33.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubSubSmulEqZeroOfSmulEqZero
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
import Definitions.hex_0c.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatCastIsUnit
import Definitions.hex_55.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLiftToThickening
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_57.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLiftStatement
import Definitions.hex_bd.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemMapBasis
import Theorems.hex_17.hex_32.Thm_GlobalTheory_CompanionTheory_TowerNI_twist
import Theorems.hex_14.hex_4a.Thm_GlobalTheory_CompanionTheory_TowerNI_mem_map_basis
import Theorems.hex_f6.hex_b5.Thm_GlobalTheory_CompanionTheory_TowerNI_eE_single
import Theorems.hex_c1.hex_c1.Thm_GlobalTheory_CompanionTheory_BaseAcris_main
import Theorems.hex_a5.hex_bc.Thm_GlobalTheory_CompanionTheory_ContFn_main
import Theorems.hex_33.hex_80.Thm_GlobalTheory_CompanionTheory_FilMul_main
import Theorems.hex_5b.hex_3e.Thm_GlobalTheory_CompanionTheory_LocAic_main
import Theorems.hex_b6.hex_32.Thm_GlobalTheory_CompanionTheory_PerfFil_Expand_main
import Theorems.hex_74.hex_eb.Thm_GlobalTheory_CompanionTheory_ReesBasis_main
import Theorems.hex_9d.hex_7b.Thm_GlobalTheory_CompanionTheory_SecRules_main
import Theorems.hex_d1.hex_b9.Thm_GlobalTheory_CompanionTheory_TensOne_main
import Theorems.hex_45.hex_f6.Thm_GlobalTheory_CompanionTheory_ThickHom_main
import Theorems.hex_29.hex_b6.Thm_GlobalTheory_CompanionTheory_TowerAcr_map_map
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerNI
variable {b : Base} {L : b.Fun} {Λ₀ : Type} [CommRing Λ₀] (c : Λ₀ →+* b.R)
namespace GlobalTheory.CompanionTheory.TowerNI
theorem _root_.solution {ρ : ℕ → ℕ} (hρ : Slow ρ) (μ : Λ₀) (hμ : c μ ∈ b.I) {d : ℕ}
    {ι₁ ι₂ : SingleObj (Gam d) ⥤ Thick L} (θ : ι₁ ⟶ ι₂) {ι E : Type} [CommRing E]
    [Algebra (ι₁.obj (SingleObj.star _)).B E]
    (bb : Module.Basis ι (ι₁.obj (SingleObj.star _)).B E) (a₀ : ι) (hb₀ : bb a₀ = 1)
    (e₀ : E →+* (ι₂.obj (SingleObj.star _)).B) (he₀ : Function.Bijective e₀)
    (hθ : ∀ z, e₀ (algebraMap _ E z) = Thick.Hom.φ (θ.app (SingleObj.star _)) z)
    (χ : Gam d → ι → Λ₀) (hχ : ∀ g, χ g a₀ = 1)
    (heig : ∀ (g : Gam d) a, Thick.Hom.φ (ι₂.map (X := SingleObj.star _) (Y := SingleObj.star _) g) (e₀ (bb a)) =
      (ι₂.obj (SingleObj.star _)).i (c (χ g a)) * e₀ (bb a))
    (𝔞 : ℕ → Ideal b.R)
    (h𝔞₁ : ∀ r, (ι₁.obj (SingleObj.star _)).pdPow r = (𝔞 r).map (ι₁.obj (SingleObj.star _)).i)
    (h𝔞₂ : ∀ r, (ι₂.obj (SingleObj.star _)).pdPow r = (𝔞 r).map (ι₂.obj (SingleObj.star _)).i)
    (hflat : (ι₁.obj (SingleObj.star _)).i.Flat)
    (hmove : ∀ (k : Fin d) z, Thick.Hom.φ (ι₁.map (X := SingleObj.star _) (Y := SingleObj.star _) (gen k)) z - z ∈
      Ideal.span {(ι₁.obj (SingleObj.star _)).i (c μ)})
    (htw : ∀ a, a ≠ a₀ → ∃ (k : Fin d) (w ξ : b.R), c μ = (c (χ (gen k) a) - 1) * w * ξ ∧ IsNilpotent ξ ∧
      ∀ r, Ideal.span {ξ} * 𝔞 (ρ r) ≤ 𝔞 (ρ (r + 1))) :
    Nonempty (NI (Polynomial.X : Polynomial ℤ) (Functor.whiskerRight θ (pdFlt L c ρ hρ μ hμ).rees)) := by
  have hi : ∀ x, Thick.Hom.φ (θ.app (SingleObj.star _)) ((ι₁.obj (SingleObj.star _)).i x) = (ι₂.obj (SingleObj.star _)).i x :=
    Thick.Hom.comm _
  refine GlobalTheory.CompanionTheory.ReesBasis.main (pdFlt L c ρ hρ μ hμ) ι₁ ι₂ θ a₀ (eE c (θ.app _) bb e₀ he₀ hθ) χ ?_ ?_ hχ ?_ ?_
  · intro m
    refine (eE_single (θ.app _) bb e₀ he₀ hθ a₀ m).trans ?_
    rw [hb₀, map_one, mul_one]
    rfl
  · intro g a m
    have hn : ∀ x, Thick.Hom.φ (θ.app (SingleObj.star _)) (Thick.Hom.φ (ι₁.map (X := SingleObj.star _) (Y := SingleObj.star _) g) x) =
        Thick.Hom.φ (ι₂.map (X := SingleObj.star _) (Y := SingleObj.star _) g) (Thick.Hom.φ (θ.app (SingleObj.star _)) x) := fun x =>
      RingHom.congr_fun (congrArg Thick.Hom.φ (θ.naturality (X := SingleObj.star _) (Y := SingleObj.star _) g)) x
    refine (congrArg _ (eE_single (θ.app _) bb e₀ he₀ hθ a m)).trans (Eq.trans ?_ (eE_single (θ.app _) bb e₀ he₀ hθ a _).symm)
    show Thick.Hom.φ (ι₂.map (X := SingleObj.star _) (Y := SingleObj.star _) g) (Thick.Hom.φ (θ.app (SingleObj.star _)) m * e₀ (bb a)) =
      Thick.Hom.φ (θ.app (SingleObj.star _)) ((ι₁.obj (SingleObj.star _)).i (c (χ g a)) * Thick.Hom.φ (ι₁.map (X := SingleObj.star _) (Y := SingleObj.star _) g) m) * e₀ (bb a)
    rw [map_mul, map_mul, heig, hn, hi]
    ring
  · intro r z
    let z' : ι →₀ (ι₁.obj (SingleObj.star _)).B := z
    have hc : ((e₀.comp (algebraMap _ E)).comp (ι₁.obj (SingleObj.star _)).i) = (ι₂.obj (SingleObj.star _)).i :=
      RingHom.ext fun x => by rw [RingHom.comp_apply, RingHom.comp_apply, hθ, hi]
    have hm : (𝔞 (ρ r)).map (ι₂.obj (SingleObj.star _)).i =
        (((𝔞 (ρ r)).map (ι₁.obj (SingleObj.star _)).i).map (algebraMap _ E)).map e₀ := by
      rw [Ideal.map_map, Ideal.map_map, ← hc, RingHom.comp_assoc]
    have hq := Ideal.comap_map_of_bijective e₀ he₀ (I := ((𝔞 (ρ r)).map (ι₁.obj (SingleObj.star _)).i).map (algebraMap _ E))
    show e₀ (bb.repr.symm z') ∈ (ι₂.obj (SingleObj.star _)).pdPow (ρ r) ↔ ∀ a, z' a ∈ (ι₁.obj (SingleObj.star _)).pdPow (ρ r)
    rw [h𝔞₂, hm, h𝔞₁, ← mem_map_basis bb _ z', ← Ideal.mem_comap, hq]
  · intro a ha
    obtain ⟨k, w, ξ, hμ', hξ, hr⟩ := htw a ha
    obtain ⟨h1, h2⟩ := twist (ι₁.obj (SingleObj.star _)).i hflat
      (Thick.Hom.φ (ι₁.map (X := SingleObj.star _) (Y := SingleObj.star _) (gen k)))
      (RingHom.ext (Thick.Hom.comm _)) (c (χ (gen k) a)) w ξ (c μ) hμ' hξ (hmove k)
    refine ⟨k, h1, fun r x hx => ?_⟩
    have hx' : (show (ι₁.obj (SingleObj.star _)).B from x) ∈ (𝔞 (ρ r)).map (ι₁.obj (SingleObj.star _)).i := by
      rw [← h𝔞₁]; exact hx
    obtain ⟨y, hy, e⟩ := h2 _ _ hx'
    refine ⟨y, ?_, e⟩
    show y ∈ (ι₁.obj (SingleObj.star _)).pdPow (ρ (r + 1))
    rw [h𝔞₁]
    exact Ideal.map_mono (hr r) hy
end GlobalTheory.CompanionTheory.TowerNI
