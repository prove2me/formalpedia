-- Prove2me | solution 1 for GlobalTheory.FunObj.LocTensor.exists_idemSum_locPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:10:43.532678+00:00
-- url     : https://prove2.me/submissions/9a6997cd-a3fe-4682-b3ff-e83d47f9a258

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_9b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasLocalSmall
import Theorems.hex_a5.hex_06.Thm_GlobalTheory_FunObj_Good_locPl_cases
import Theorems.hex_b0.hex_5d.Thm_GlobalTheory_FunObj_Good_under_injOn
import Theorems.hex_f9.hex_26.Thm_GlobalTheory_GridIdem_exists_isIdemSum
import Theorems.hex_b8.hex_91.Thm_GlobalTheory_IdemPrime_exists_isIdemAt
import Theorems.hex_d0.hex_00.Thm_GlobalTheory_IdemSupport_isConjPl_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_11.hex_e2.Thm_GlobalTheory_MovedIdem_exists_isIdemAt
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_4a.hex_5f.Thm_GlobalTheory_StdFrames_exists_isIdemAt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.LocTensor
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV ValuativeRel GlobalTheory.PlaceModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
variable {T₀ : Type} {L : LevCh D T₀} {sc : Consts} {G : GridData L sc}
variable {W : G.Weil} (B : Frames G) (ρ : RealMatch W) (t : T₀) (i j : Fin D.R.m) {μ₀ : T₀}
namespace GlobalTheory.FunObj.LocTensor
theorem _root_.solution (hL : L.Is μ₀) (G : GridData L sc) (t : T₀) : ∃ e, IsIdemSum e (locPl G t) := by
  refine GlobalTheory.GridIdem.exists_isIdemSum _ (fun w hw => ?_) fun w hw w' hw' h => Good.under_injOn hL G t hw hw' h
  rcases Good.locPl_cases hw with ⟨a, b⟩ | ⟨-, -, b⟩
  · exact b ▸ G.pl.w_split _ a
  · exact exists_isIdemAt fun h => (hL.Q_pl t w b).2 w b ((GlobalTheory.IdemSupport.isConjPl_iff _ _).2 h.symm)
end GlobalTheory.FunObj.LocTensor
