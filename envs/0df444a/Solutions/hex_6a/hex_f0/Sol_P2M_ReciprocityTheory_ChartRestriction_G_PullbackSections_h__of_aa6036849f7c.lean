-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_h__of_aa6036849f7c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:33:03.966127+00:00
-- url     : https://prove2.me/submissions/9419d4bc-9178-471a-8e8f-2102649b3486

import Definitions.hex_92.hex_f0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridge
import Definitions.hex_0e.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_47.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gs_secCP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {S T : Type} [CommRing S] [CommRing T] (ψ : S →+* T) (x : Sp S ⟶ Xo.X)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (s0 : LB.Sec (PPx x)) (y : (tB ψ x).G.left) (j : PUnit → Xo.univ.t.PP.L.ι)
    (k : PUnit → PUnit → Xo.univ.t.PP.L.ι) (hj : (mB ψ x).φ y ∈ (tA x).PP.L.U j) (hk : y ∈ (tB ψ x).PP.L.U k) :
    gs (mB ψ x).φ y _ ((θA x s0).f j) =
      (gw (idIso ((tA x).PP.L.pull (mB ψ x).φ)) (𝟙 _) y j k).val * gs (𝟙 _) y _ ((σB ψ x s0).f k) := by
  have hk' : (mB ψ x).φ y ∈ (tA x).PP.L.U (k PUnit.unit) := mem_pull.1 hk
  have e1 := gm_pull_g (tA x).PP.L (mB ψ x).φ (𝟙 _) y (fun _ => j) k (mem_pull.2 hj) hk
  rw [Category.id_comp] at e1
  have e2 : gs (𝟙 _) y ((tB ψ x).PP.L.U k) ((σB ψ x s0).f k) =
      gs (mB ψ x).φ y ((tA x).PP.L.U (k PUnit.unit)) ((θA x s0).f (k PUnit.unit)) :=
    (gs_secCP (cpσ ψ x) (θA x s0) (𝟙 _) y k hk).trans (by rw [Category.id_comp]; rfl)
  rw [e2, gs_compat (θA x s0) (mB ψ x).φ y hj hk']
  exact congrArg (· * _) (congrArg Units.val e1.symm)
end ReciprocityTheory.ChartRestriction.G.PullbackSections
