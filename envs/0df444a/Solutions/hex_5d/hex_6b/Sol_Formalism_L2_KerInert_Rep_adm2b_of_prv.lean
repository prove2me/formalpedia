-- Prove2me | solution 1 for Formalism.L2.KerInert.Rep.adm2b_of_prv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:48:50.703408+00:00
-- url     : https://prove2.me/submissions/e1141e22-8752-4c84-99ff-3bbbe460c963

import Definitions.hex_6b.hex_f2.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRep
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_ad.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_SclY
import Definitions.hex_4a.hex_ae.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAsm
import Theorems.hex_56.hex_5f.Thm_Formalism_L2_KerInert_Rep_representativeCondition_of_curve_orthAll
import Theorems.hex_f9.hex_06.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_adm_two_pendant_iff_representative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Rep
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top Formalism.L2.KerInert.K1
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp OcC Frm thA thFOf)
open Formalism.MainNotions.FormalGroupSystem (Sys)
namespace Formalism.L2.KerInert.Rep
theorem _root_.solution (D : Formalism.BasicNotions.D7) {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) (X : Sys p) [IsFractionRing X.G.O X.G.Kf]
    (E : Formalism.L2.G.Pend.CEmbC X.G) (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (hst : Formalism.L2.G.Pend.FinStab X.Lv)
    {g : Formalism.MainNotions.GL3Theta.G1 p} (hLT : Formalism.L2.G.Pend.LTIso g) {T : Type} (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ T)
    (F : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (T × Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj j).m + 1)) ℂ_[p])
    (hB : BeProp p (Formalism.L2.G.Pend.beLT hLT)) (g2 g3 ε s2 : MaximalUnramifiedExtension p)
    (hC : CurveAt p (Formalism.L2.G.Pend.beLT hLT) g2 g3 ε s2) (hO : OrthAll X E hfin pos F g2 g3 s2 ε) :
    adm2b D X (Formalism.L2.G.Pend.pendT X E hfin hst hLT pos F) :=
  (Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.adm_two_pendant_iff_representative D X E hfin hst hLT pos F).2
    (representativeCondition_of_curve_orthAll h5 X E hfin _ pos F hB g2 g3 ε s2 hC hO)
end Formalism.L2.KerInert.Rep
