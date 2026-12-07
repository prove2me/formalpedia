-- Prove2me | solution 1 for GlobalTheory.AinfK.Sep.red_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:03:18.956039+00:00
-- url     : https://prove2.me/submissions/c358e160-1019-4c18-b7b4-baba75c77174

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_6f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusCompatibleThetaZero
import Theorems.hex_95.hex_ad.Thm_GlobalTheory_AinfK_Sep_tilt_eq_zero_of_chain
import Theorems.hex_a6.hex_d5.Thm_GlobalTheory_AinfK_dvd_thetaK_sub
import Theorems.hex_0d.hex_cb.Thm_GlobalTheory_AinfK_red_frobq
import Theorems.hex_b4.hex_f8.Thm_GlobalTheory_LTTilt_not_isUnit_intToOC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.AinfK GlobalTheory.AinfK.Sep
namespace GlobalTheory.AinfK.Sep
theorem _root_.solution {l : ℕ} [Fact l.Prime] (K : FinExt l) {π : ↥(OL K)} (hπ : Irreducible π) (w : ℕ → AK K)
    (h1 : ∀ n, frobq K (w (n + 1)) = w n) (h2 : ∀ n, thetaK K (w n) = 0) : red K (w 0) = 0 :=
  tilt_eq_zero_of_chain (fK K) (NeZero.pos _) (intToOC K π) (GlobalTheory.LTTilt.not_isUnit_intToOC K hπ)
    (fun n => red K (w n))
    (fun n => (congrArg (red K) (h1 n)).symm.trans (red_frobq (w (n + 1))))
    (fun n => by
      have h := dvd_thetaK_sub hπ (w n)
      rwa [h2 n, zero_sub, dvd_neg] at h)
end GlobalTheory.AinfK.Sep
