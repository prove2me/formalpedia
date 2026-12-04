-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerAcr.pt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:24:51.962374+00:00
-- url     : https://prove2.me/submissions/e78ee0c9-cecc-49c1-81ba-6462e6edd934

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_b5.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingUniversalPropertyStatement
import Definitions.hex_a8.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleLiftingOfNilIdeal
import Definitions.hex_46.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLift
import Theorems.hex_29.hex_b6.Thm_GlobalTheory_CompanionTheory_TowerAcr_map_map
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerAcr
namespace GlobalTheory.CompanionTheory.TowerAcr
theorem _root_.solution {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {F : Fn O} {κ : O →+* OC l} {d : ℕ} {s : F.Small d}
    (𝒯 : Tower κ s) (k : Bool) (n : ℕ)
    (𝓛 : Lift s.a (fun k => (s.T k : s.R)) (bs l k n).R (bs l k n).I (κb κ k n))
    (δ : DividedPowers ((bs l k n).I.map 𝓛.i)) (hδ : IsDPMorphism (bs l k n).γ δ 𝓛.i) (hp : (bs l k n).p ≠ 0)
    (hn : IsNilpotent ((bs l k n).p : (bs l k n).R))
    (θ : liftObj s (b := bs l k n) rfl 𝓛 δ hδ hp hn ⟶ (gE F κ k n).obj 𝒯.obj) (r : s.R) :
    Ideal.quotientMap (JJ k 𝒯.A n) θ.φ θ.hle (𝓛.j r) = uJ k 𝒯.A n (𝒯.g r) := by
  have h2 : F.Pt.map (CommRingCat.ofHom (Ideal.quotientMap (JJ k 𝒯.A n) θ.φ θ.hle))
      (F.Pt.map (CommRingCat.ofHom 𝓛.j) s.y₀) =
      F.Pt.map (CommRingCat.ofHom (uJ k 𝒯.A n)) (F.Pt.map (CommRingCat.ofHom 𝒯.g) s.y₀) :=
    congrArg (fun z => (Subtype.val z).2) θ.pt
  have h3 := (map_map (G := F.Pt) 𝓛.j (Ideal.quotientMap (JJ k 𝒯.A n) θ.φ θ.hle) s.y₀).symm.trans
    (h2.trans (map_map (G := F.Pt) 𝒯.g (uJ k 𝒯.A n) s.y₀))
  obtain ⟨g0, -, huniq⟩ := s.univ (CommRingCat.of (𝒯.A.Acr n ⧸ JJ k 𝒯.A n))
    (F.Pt.map (CommRingCat.ofHom ((uJ k 𝒯.A n).comp 𝒯.g)) s.y₀) _
    (F.ov_map (CommRingCat.ofHom ((uJ k 𝒯.A n).comp 𝒯.g)) s.ov)
  have e1 := huniq _ h3
  have e2 := huniq ((uJ k 𝒯.A n).comp 𝒯.g) rfl
  exact RingHom.congr_fun (e1.trans e2.symm) r
end GlobalTheory.CompanionTheory.TowerAcr
