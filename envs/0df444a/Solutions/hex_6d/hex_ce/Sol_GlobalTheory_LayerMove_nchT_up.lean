-- Prove2me | solution 1 for GlobalTheory.LayerMove.nchT_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T01:01:44.628056+00:00
-- url     : https://prove2.me/submissions/f0665631-9782-4681-99b6-e40f41e5b6df

import Mathlib
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CongrFunHeq
import Definitions.hex_61.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowReadingsSameRowsIdentifyDefiniteFormsStatement
import Definitions.hex_9f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowsSameGeometricHalf
import Definitions.hex_d5.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKeptChoiceUpperLattice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_25.hex_38.Thm_Formalism_L2_DIV_QLocJoint_div
import Theorems.hex_a1.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_div
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.HeightCounting.Up GlobalTheory.Mem.SRe GlobalTheory.Mem.R3.Rw
open GlobalTheory.HeightCounting GlobalTheory.Mem.R3.Tr
noncomputable section
open GlobalTheory GlobalTheory.LayerMove
set_option maxHeartbeats 4000000
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl}
  (S' : SStage B w.C Z.W) (N : ∀ u, Submodule (𝓞 B.LL) (Z.V.div.Nu u).V) (h : B.Word → ℝ) {nch : NChoice (w.D Z)}
  {xd : ThData (w.D Z)}
namespace GlobalTheory.LayerMove
theorem _root_.solution (n : NchT w Z Wt nch) : Nonempty (NchT w (upL Z S' N h) Wt (nchUp S' N h nch)) :=
  Nonempty.intro
    {
      tp :=
        { xi := fun a => n.tp.1 a, xi_inj := n.tp.2, xi_fin := fun μ => n.tp.3 μ, xi_triv := fun μ => n.tp.4 μ,
          xi_tame := fun μ v => n.tp.5 μ v, psi := fun a => n.tp.6 a,
          trueColumnChoices_heckeChar_reference_eq_one := n.tp.7, xi_star := n.tp.8, xi_star' := n.tp.9,
          xi_tw := fun w_1 => n.tp.10 w_1,
          psi_is := fun w_1 a =>
            { ord := (n.tp.11 w_1 a).1, triv := (n.tp.11 w_1 a).2, tame := fun v => (n.tp.11 w_1 a).3 v,
              ram := fun v =>
                { mp := fun a_1 => ((n.tp.11 w_1 a).4 v).1 a_1, mpr := fun a_1 => ((n.tp.11 w_1 a).4 v).2 a_1 },
              atl := fun v a_1 x => (n.tp.11 w_1 a).5 v a_1 x, split := fun v a_1 => (n.tp.11 w_1 a).6 v a_1 },
          psi_un := fun w_1 a => n.tp.12 w_1 a },
      xi := n.xi, psi := n.psi,
      tie :=
        { twOf_eq := fun a => n.tie.1 a, twSide_eq := fun a => n.tie.2 a, Q_eq := fun a => n.tie.3 a, psi_eq := n.tie.4,
          embedding_baseField_condition := fun w_1 x y z a a_1 => n.tie.5 w_1 x y z a a_1 },
      Q := n.Q, chrPsi := n.chrPsi }
end GlobalTheory.LayerMove
