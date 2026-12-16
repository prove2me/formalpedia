-- Prove2me | solution 1 for Formalism.L2.KerInert.AdmGA.admissible_of_charts_lattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:41:56.087097+00:00
-- url     : https://prove2.me/submissions/b7d318ab-9eb5-4edb-a134-ec07ba5776d7

import Definitions.hex_c6.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAdmRec
import Definitions.hex_2a.hex_94.Def_Formalism_LocalToGlobal_InertKernelTheory_ScalG
import Definitions.hex_e3.hex_a1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepLt
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3b.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalModelLatticesAdmissibleSmall
import Theorems.hex_31.hex_95.Thm_Formalism_L2_KerInert_AdmGA_admissible_of_charts
import Theorems.hex_df.hex_f5.Thm_Formalism_L2_G_Pend_repOf_lat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.L2.GlobalTheoryTheory.Comp
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.AdmGA
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.PairingIndexBounds.F
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {D : D7}
namespace Formalism.L2.KerInert.AdmGA
theorem _root_.solution (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (cp : ChartPts X D) (a : 𝓞 D.host.E)
    (bad : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (h : ∀ j (La : X.Lt j), (X.Pj j).IsLatTup La.2 → ChartOK cp a j La) :
    Formalism.L2.KerInert.KG.AdmG X hfin D (fdOfCharts cp a bad) :=
  admissible_of_charts hfin cp a bad (fun j L0 hL0 => h j L0 (repOf_lat X.Lv hfin j L0 hL0)) (fun j La' hLa' => h (j + 1) La' hLa')
end Formalism.L2.KerInert.AdmGA
