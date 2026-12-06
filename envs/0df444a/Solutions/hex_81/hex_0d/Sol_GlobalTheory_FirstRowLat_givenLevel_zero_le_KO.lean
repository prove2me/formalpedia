-- Prove2me | solution 1 for GlobalTheory.FirstRowLat.givenLevel_zero_le_KO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:17:25.925131+00:00
-- url     : https://prove2.me/submissions/2f334816-317b-4352-8b56-cd7f4a726d65

import Mathlib
import Definitions.hex_59.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowShiftEq
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowMapVUpdateZero
import Definitions.hex_d1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColPtInvMemStdLatIff
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGridBlockCongruenceTypePrimeDescription
import Definitions.hex_f5.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGridBlockCongruenceOffTypePrimeDescription
import Definitions.hex_32.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevRowSuccInfUA
import Definitions.hex_df.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowPt0InvMemStdLatIff
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0a.hex_47.Thm_GlobalTheory_Adopt_thetaGridBlockCongruence_offTypePrime_description
import Theorems.hex_8c.hex_7a.Thm_GlobalTheory_Adopt_thetaGridBlockCongruence_typePrime_description
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.LastVertexInv GlobalTheory.LastVertexMove GlobalTheory.FirstRowVertex
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.FirstRowLat
variable {D : D7}
namespace GlobalTheory.FirstRowLat
theorem _root_.solution {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) (t : T) (w : Pl D.host.E)
    (k : ℕ) (hk : 1 ≤ k) (g : GL (Fin ((locGrid G t w).rank (0, k))) (Kw w)) (hg : g ∈ givenLevel G t w (0, k)) :
    g ∈ GlobalTheory.SplitWeil.KO (Kw w) (Fin ((locGrid G t w).rank (0, k))) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  change g ∈ (stepGroup L t w (j + 1)).map (GlobalTheory.StepData.reGL (ixFin G t w (j + 1))).toMonoidHom at hg
  by_cases hP : w ∈ L.Pg
  · exact ((GlobalTheory.Adopt.thetaGridBlockCongruence_typePrime_description G t w hP (j + 1) g).1 hg).1
  · exact ((GlobalTheory.Adopt.thetaGridBlockCongruence_offTypePrime_description G t w hP (j + 1) g).1 hg).1
end GlobalTheory.FirstRowLat
