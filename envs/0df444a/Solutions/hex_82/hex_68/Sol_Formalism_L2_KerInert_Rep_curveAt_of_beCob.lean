-- Prove2me | solution 1 for Formalism.L2.KerInert.Rep.curveAt_of_beCob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:57:37.449997+00:00
-- url     : https://prove2.me/submissions/e690db07-3046-4786-9b10-9aad4f67509a

import Definitions.hex_6b.hex_f2.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRep
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_ad.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_SclY
import Definitions.hex_4a.hex_ae.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAsm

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
theorem _root_.solution (H : Formalism.L2.KerInert.BeCob.BeCobTie) (D : Formalism.BasicNotions.D7)
    (cc : Ideal (NumberField.RingOfIntegers D.host.K)) (δ : ℂ) {l : ℕ} [Fact l.Prime] {g : Formalism.MainNotions.GL3Theta.G1 l}
    (hLT : Formalism.L2.G.Pend.LTIso g) (hA : Formalism.MainNotions.GL3Theta.At D cc δ g) (h5 : 5 ≤ l) (hI : Formalism.MainNotions.GL3Theta.InertK D l)
    (hM : Formalism.MainNotions.GL3Theta.ModelOverW g.lam g.abelian₂ g.C) :
    ∃ g2 g3 ε s2 : MaximalUnramifiedExtension l, CurveAt l (Formalism.L2.G.Pend.beLT hLT) g2 g3 ε s2 := by
  obtain ⟨-, ⟨F, hF⟩, g2, g3, ε, s2, h1, h2, h3, h4, h6, h7, h8⟩ := H D cc δ l g hLT hA h5 hI hM
  exact ⟨g2, g3, ε, s2, h1, h2, h3, h4, h6, h7, F, hF, h8 F hF⟩
end Formalism.L2.KerInert.Rep
