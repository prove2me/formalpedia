-- Prove2me | solution 1 for GlobalTheory.TwU.AtTrue.ZeroChart.range_eCls0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:23:32.075567+00:00
-- url     : https://prove2.me/submissions/803535db-49ce-4341-9abd-c06ed4ee8d06

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_b3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartsReadingStepZero
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_c2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroChartOfMemberLevel
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_95.hex_a2.Thm_GlobalTheory_Mem_Col2_ClsZero_stepZero_corresponding_representatives_same_deco
import Theorems.hex_ed.hex_3b.Thm_GlobalTheory_Mem_Col2_TC_Chart0_stab_range0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU GlobalTheory.TwU.AtTrue
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.AtTrue GlobalTheory.TwU.AtTrue.ZeroChart
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
namespace GlobalTheory.TwU.AtTrue.ZeroChart
theorem _root_.solution (hI : I.Ok) (l : I.Laws) (u : B.Word) (a : I.ι) (c : (I.stp u I.mu0 0).Cl)
    (γ : GL (Fin (B.R.N 0)) B.host.E) :
    γ ∈ (MemChart.stM (Chart0.lvG I a) (Chart0.lvQ I a) ((I.Tp a).pref u 0) (I.pref u a 0) (I.eCls0 l u a c)).range ↔
      γ ∈ (MemChart.stM (Chart0.lvG I I.mu0) (Chart0.lvQ I I.mu0) ((I.Tp I.mu0).pref u 0) (I.pref u I.mu0 0) c).range := by
  rw [Chart0.stab_range0 I hI, Chart0.stab_range0 I hI]
  have e : I.eCls0 l u a c = I.cl0 u a (l.idx0 a).some c := rfl
  rw [e, ClsZero.stepZero_corresponding_representatives_same_deco hI]
end GlobalTheory.TwU.AtTrue.ZeroChart
