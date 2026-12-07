-- Prove2me | solution 1 for GlobalTheory.LvT.Built.UK.above_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:19.410891+00:00
-- url     : https://prove2.me/submissions/35cd20b0-0851-401d-ae26-44c4a21fab65

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_1b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeLawPointKernelOfCoefficientKernel
import Theorems.hex_02.hex_ce.Thm_GlobalTheory_LvT_Built_UK_above_image
import Theorems.hex_bb.hex_00.Thm_GlobalTheory_LvT_Built_UK_above_injOn
import Theorems.hex_76.hex_f4.Thm_GlobalTheory_LvT_inc_finite_stable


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
include R
namespace GlobalTheory.LvT.Built.UK
theorem _root_.solution {b : (B.I.S i).β} (v : B.ch.A.vT) (d : (B.I.S i).D b) :
    {d₁ | Above (B.J.A i) b (B.pr v) d d₁}.Finite :=
  Set.Finite.of_finite_image (above_image R 1 v d ▸ ((inc_finite_stable D u _ i M v).1 _).1) (above_injOn R 1 v d)
end GlobalTheory.LvT.Built.UK
