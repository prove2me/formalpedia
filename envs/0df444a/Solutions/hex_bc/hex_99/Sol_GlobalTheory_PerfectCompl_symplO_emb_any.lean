-- Prove2me | solution 1 for GlobalTheory.PerfectCompl.symplO_emb_any
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:52:21.975644+00:00
-- url     : https://prove2.me/submissions/c8a295f7-835d-419e-962a-18f9f186ba5b

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_04.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalDualComplementSandwich
import Theorems.hex_e8.hex_04.Thm_GlobalTheory_PerfectCompl_hO_emb_right
import Theorems.hex_54.hex_64.Thm_GlobalTheory_PerfectCompl_hO_emb_left
import Theorems.hex_49.hex_7b.Thm_GlobalTheory_PerfectCompl_pr_emb
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_6c.hex_ba.Thm_GlobalTheory_MixModel_symplO_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PerfectCompl
open GlobalTheory.MixModel
variable {D : D7}
variable (V W : HSp D)
namespace GlobalTheory.PerfectCompl
theorem _root_.solution {a b : ℕ} {P P' : Matrix (Fin W.rank) (Fin a) D.host.E}
    {Q Q' : Matrix (Fin b) (Fin V.rank) D.host.E}
    (hA : Pᴴ * W.gram * P' = 1) (hB : Q' * V.gram⁻¹ * Qᴴ = 1) (s : Mx D a b) (z : WO V W) :
    symplO V W (GlobalTheory.IsoMean.emb V W P' Q' s) z =
      symplO V W (GlobalTheory.IsoMean.emb V W P' Q' s) (GlobalTheory.IsoMean.emb V W P Q (pr V W P' Q' z)) := by
  rw [symplO_eq, symplO_eq, hO_emb_left, hO_emb_right, pr_emb V W hA hB]
end GlobalTheory.PerfectCompl
