-- Prove2me | solution 1 for Formalism.L2.KerInert.Rep.representativeCondition_of_curve_orthAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:24:57.819952+00:00
-- url     : https://prove2.me/submissions/34ed722f-9f92-47c0-9ce6-7ec2c36fd95d

import Definitions.hex_6b.hex_f2.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRep
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_ad.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_SclY
import Definitions.hex_4a.hex_ae.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAsm
import Theorems.hex_c7.hex_3e.Thm_Formalism_L2_KerInert_Rep_k1gen_of_orth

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
theorem _root_.solution {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) (X : Sys p) [IsFractionRing X.G.O X.G.Kf]
    (E : Formalism.L2.G.Pend.CEmbC X.G) (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (be : MvPowerSeries (Fin 2) (K0 p))
    {T : Type} (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ T)
    (F : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (T × Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj j).m + 1)) ℂ_[p])
    (hB : BeProp p be) (g2 g3 ε s2 : MaximalUnramifiedExtension p) (hC : CurveAt p be g2 g3 ε s2)
    (hO : OrthAll X E hfin pos F g2 g3 s2 ε) :
    Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.RepresentativeCondition X E hfin be pos F := by
  intro j _ L0 h0 La' hL' φ
  exact k1gen_of_orth h5 hB hC (hO j L0 h0 La' hL' φ)
end Formalism.L2.KerInert.Rep
