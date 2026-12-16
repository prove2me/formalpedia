-- Prove2me | solution 1 for GlobalTheory.T.finiteDatum_pair_classes_has_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:32:24.719281+00:00
-- url     : https://prove2.me/submissions/0731d519-04d3-4051-9f1c-1d0688cfc47c

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumPairClassesExplicit
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_cd.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumPairClassesHasReaderLevelStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_85.hex_e4.Thm_GlobalTheory_TwV_datLoc_classes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ Xi muT, AdLawAt A dtU a Xi muT → ∀ i (hi : i + 1 ≤ D.R.m) c c', DatLoc D t.cc (ssRec t u μ) (t.rd u μ).lev (t.seam.lat ((t.rd u μ).N i c)) (t.seam.lat ((t.rd u μ).N (i + 1) c')) (fun x => (t.rd u μ).Xi i c c' (seamHom t.seam x))) := by
  first | exact @GlobalTheory.TwV.datLoc_classes | exact GlobalTheory.TwV.datLoc_classes | (intros; apply GlobalTheory.TwV.datLoc_classes <;> assumption)
end _root_.GlobalTheory.T
