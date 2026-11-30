-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__genus_mass_pos_of_mass_lower_bound_46c8edaa43d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:39:52.800531+00:00
-- url     : https://prove2.me/submissions/51aec31a-462b-4c37-b318-4acb30825ee4

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
import Theorems.hex_76.hex_d4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_NT_ge_677c515f0def
import Theorems.hex_f9.hex_de.Thm_Formalism_MainNotions_BridgeLemma_massS_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 A : ℝ} (h3 : VanishingOnXAndXPlusMass.PointsLemma D u) :
    GenusMassPositive D large₂ u u' C' Cl Cg cb Cu cT CT C0 A := by
  intro hH F0 he hz what₂ hrows Λ hΛ
  obtain ⟨_, hp, _, h3T, _, hsp, _⟩ := hH.2.1
  have h := ((h3 hp h3T hsp F0 he hz what₂ hrows).2 Λ hΛ).2
  refine lt_of_lt_of_le ?_ h
  have h1 := Formalism.MainNotions.BridgeLemma.massS_pos D D.R.k
  have h2 := c3sub_NT_ge D u
  positivity
end Formalism.MainNotions.BridgeLemma₂
