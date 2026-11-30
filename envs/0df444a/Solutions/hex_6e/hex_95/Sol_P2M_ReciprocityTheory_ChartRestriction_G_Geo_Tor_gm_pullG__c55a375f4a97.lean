-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullG__c55a375f4a97
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:02:47.263619+00:00
-- url     : https://prove2.me/submissions/6bb00e97-5244-4d28-bf3a-71d99a6a0c70

import Definitions.hex_17.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVPf
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_7f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVHom
import Theorems.hex_ba.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull_iff
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y : Scheme.{0}}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {Z : Scheme.{0}} {M : LB X} (f : Y ⟶ X) (g : Z ⟶ Y) (z : Z) (j j' : PUnit → M.ι)
    (hz : g z ∈ (M.pull f).U j ⊓ (M.pull f).U j') :
    gm g z _ ((M.pull f).g j j') = gm (g ≫ f) z (M.U (j ⟨⟩) ⊓ M.U (j' ⟨⟩)) (M.g (j ⟨⟩) (j' ⟨⟩)) := by
  have h1 : f (g z) ∈ M.U (j ⟨⟩) ⊓ M.U (j' ⟨⟩) :=
    ⟨(mem_pull_iff f j _).1 (Opens.mem_inf.1 hz).1, (mem_pull_iff f j' _).1 (Opens.mem_inf.1 hz).2⟩
  show gm g z _ (∏ _k : PUnit, _) = _
  simp only [zpow_one]
  refine (congrArg (gm g z _) (Fintype.prod_unique _)).trans ?_
  exact (gm_res g z _ hz _).trans (gm_pull g f z _ h1 _)
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
