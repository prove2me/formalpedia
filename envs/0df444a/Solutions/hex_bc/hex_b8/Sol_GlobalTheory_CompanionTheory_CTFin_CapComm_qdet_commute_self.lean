-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.CapComm.qdet_commute_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:25:18.84218+00:00
-- url     : https://prove2.me/submissions/b5f1c1eb-1e3f-47c0-8a95-2c2416accfc2

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdeal
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_fb.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliOperatorsCommute
import Theorems.hex_69.hex_a5.Thm_GlobalTheory_CompanionTheory_CTFin_CapComm_commute_qdet_of
import Theorems.hex_2e.hex_4a.Thm_Formalism_REAL_qDetCentral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.CapComm
open Formalism.REAL
namespace GlobalTheory.CompanionTheory.CTFin.CapComm
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] {k : ℕ} {X : Fin k → Fin k → A}
    (hX : GlRel X) (u v : ℂ) : Commute (qdet X u) (qdet X v) :=
  commute_qdet_of (fun a b => qDetCentral A k X hX u a b) v
end GlobalTheory.CompanionTheory.CTFin.CapComm
