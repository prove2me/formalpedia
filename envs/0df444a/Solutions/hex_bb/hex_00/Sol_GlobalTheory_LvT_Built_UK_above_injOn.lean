-- Prove2me | solution 1 for GlobalTheory.LvT.Built.UK.above_injOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:32:40.335375+00:00
-- url     : https://prove2.me/submissions/40550b41-b5f6-4c23-8d7a-fad4217de99f

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_1b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeLawPointKernelOfCoefficientKernel
import Theorems.hex_53.hex_50.Thm_GlobalTheory_LvT_Built_UK_above_off
import Theorems.hex_ac.hex_d3.Thm_GlobalTheory_LvT_Built_UK_pt_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.UK
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Pts
open Formalism.HermitianLatticesTheory (localization₂)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
namespace GlobalTheory.LvT.Built.UK
theorem _root_.solution (g : M.G) {b : (B.I.S i).β} (v : B.ch.A.vT) (d : (B.I.S i).D b) :
    Set.InjOn (fun d₁ => g • R.pt b d₁) {d₁ | Above (B.J.A i) b (B.pr v) d d₁} := fun _ h _ h' e =>
  pt_inj R ((sp.off b).trans ((sp.off b).symm (above_off sp h)) (above_off sp h')) (MulAction.injective g e)
end GlobalTheory.LvT.Built.UK
