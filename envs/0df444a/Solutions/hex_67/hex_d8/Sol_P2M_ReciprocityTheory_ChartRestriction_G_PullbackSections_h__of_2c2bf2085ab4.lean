-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_h__of_2c2bf2085ab4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:29:21.240991+00:00
-- url     : https://prove2.me/submissions/f7e86592-33d9-4adb-8df0-17863f451e6b

import Definitions.hex_92.hex_f0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridge
import Definitions.hex_0e.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeB
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_94.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_of_id
import Theorems.hex_ce.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_eq_iff
import Theorems.hex_e5.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gs_of_id
import Theorems.hex_47.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gs_secCP
import Theorems.hex_6e.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gxU_fst
import Theorems.hex_db.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gxU_gxV
import Theorems.hex_dd.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_scal_eq_iff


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
theorem _root_.solution (s0 : LB.Sec (PPx x)) (hgen : ∀ s' : LB.Sec (PPx x), ∃! a : S, ∀ i, s'.f i = scal x a i * s0.f i)
    (σ : LB.Sec (tA x).PP.L) : ∃ a : S, ∀ i, σ.f i = constFn (tA x).G.hom _ a * (θA x s0).f i := by
  obtain ⟨a, ha, -⟩ := hgen (secCP (cpV x) σ)
  refine ⟨a, (sec_eq_iff _ σ (θA x s0) a).2 fun i q hq => ?_⟩
  have hJ : gxU x q ∈ (PPx x).U (fun _ => i PUnit.unit) := (cpθ x).le i hq
  have h2 := ReciprocityTheory.ChartRestriction.G.Geo.Tor.gs_of_id (gxU x) q hJ ((scal_eq_iff x _ _ a).1 ha _ (gxU x q) hJ)
  rw [gs_secCP (cpV x) σ (gxU x) q _ hJ, gxU_gxV, gxU_fst] at h2
  have e3 : gs (𝟙 _) q ((tA x).PP.L.U i) ((θA x s0).f i) =
      gs (gxU x) q ((PPx x).U (fun _ => i PUnit.unit)) (s0.f (fun _ => i PUnit.unit)) :=
    (gs_secCP (cpθ x) s0 (𝟙 _) q i hq).trans (by rw [Category.id_comp]; rfl)
  rw [e3]
  exact h2
end ReciprocityTheory.ChartRestriction.G.PullbackSections
