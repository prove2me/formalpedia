-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_phi_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:38:12.804559+00:00
-- url     : https://prove2.me/submissions/df9f2e32-60a8-4027-9aba-0ed67b7c4de6

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
import Theorems.hex_1c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen_pull
import Theorems.hex_ab.hex_18.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_e__1ce5422fea4e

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable {L : LB A.left} {k : ℤ}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {T T' : Over S} (σ : T' ⟶ T) (θ : ThetaGrp A L k T) :
    ∃ φ' : LB.Gen (thetaLB A L k (σ ≫ θ.pt)), φ'.IsGen ∧ ∀ {Z : Scheme.{0}} (r : Z ⟶ (T' ⊗ A).left) (z : Z)
      (j : Fin 2 → L.ι), r z ∈ LB.wchart L ![(snd T' A).left, (translPt A (σ ≫ θ.pt)).left] j →
        gm r z (LB.wchart L ![(snd T' A).left, (translPt A (σ ≫ θ.pt)).left] j) (φ'.s j) =
          gm (r ≫ (σ ▷ A).left) z (LB.wchart L ![(snd T A).left, (translPt A θ.pt).left] j) (θ.φ.s j) := by
  obtain ⟨φ', g, H⟩ := exists_gen_pull (L := L) ![(snd T A).left, (translPt A θ.pt).left] ![k, -k] θ.φ (σ ▷ A).left
    ![(snd T' A).left, (translPt A (σ ≫ θ.pt)).left] (eθ σ θ.pt)
  exact ⟨φ', g θ.isGen, H⟩
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
