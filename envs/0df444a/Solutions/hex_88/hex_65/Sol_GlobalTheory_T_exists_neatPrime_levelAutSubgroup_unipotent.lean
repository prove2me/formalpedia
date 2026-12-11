-- Prove2me | solution 1 for GlobalTheory.T.exists_neatPrime_levelAutSubgroup_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-11T05:00:05.568156+00:00
-- url     : https://prove2.me/submissions/2ba91f94-1b06-436f-b5f8-13bc8c2ea40a

import Mathlib
import Definitions.hex_c6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeatPrimeLevelAutSubgroupUnipotent
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Definitions.hex_19.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeatPrimeLevelAutSubgroupUnipotentStatement
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_f0.hex_af.Thm_GlobalTheory_OrbitSep_exists_neatPrime_unipAt
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H), D.host.g 0 * D.host.g 1 ∣ l.M → (∀ k, Dw.p + Dw.q + 1 < D.host.g k) → ∀ (fr : TypeFrame Dw l) (S : Subgroup (LevelAut Dw l)), (S = grpHR fr ∨ ∃ k, S = grpGHR fr k) → ∃ (I : Ideal (𝓞 D.host.E)) (g : ℕ), NeatPrime I g (Dw.p + Dw.q) ∧ l.Mb ≤ I ∧ ∀ γ ∈ S, UnipAt I γ := by
  first | exact @GlobalTheory.OrbitSep.exists_neatPrime_unipAt | exact GlobalTheory.OrbitSep.exists_neatPrime_unipAt | (intros; apply GlobalTheory.OrbitSep.exists_neatPrime_unipAt <;> assumption)
end _root_.GlobalTheory.T
