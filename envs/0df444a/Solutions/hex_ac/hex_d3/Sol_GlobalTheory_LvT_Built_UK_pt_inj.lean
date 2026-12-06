-- Prove2me | solution 1 for GlobalTheory.LvT.Built.UK.pt_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:30:18.832428+00:00
-- url     : https://prove2.me/submissions/9bc353f0-697f-4b6a-928b-103587ae629f

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_1b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeLawPointKernelOfCoefficientKernel
import Theorems.hex_fa.hex_82.Thm_GlobalTheory_LvT_Built_UK_Corr_eq_iff
import Theorems.hex_f9.hex_50.Thm_GlobalTheory_LvT_Built_UK_eq_of_pair
import Theorems.hex_ce.hex_b5.Thm_GlobalTheory_LvT_Built_UK_corr_pt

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
theorem _root_.solution {b : (B.I.S i).β} {d d' : (B.I.S i).D b} (ho : (sp.off b).r d d') (h : R.pt b d = R.pt b d') : d = d' :=
  eq_of_pair sp (B.hJ.tied i) ho fun (P : B.ch.A.vT) =>
    ((corr_pt R b d P).eq_iff (corr_pt R b d' P)).1 (by rw [h])
end GlobalTheory.LvT.Built.UK
