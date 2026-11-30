-- Prove2me | solution 1 for GlobalTheory.RowClose.heckeSplitOne_of_charTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:59:29.588148+00:00
-- url     : https://prove2.me/submissions/be76cfcb-9ab3-4e86-9610-771ea33e2d6d

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_d7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharEqOfSplitOfTied
import Definitions.hex_c0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeSplitOneOfCharTied
import Theorems.hex_ea.hex_0e.Thm_GlobalTheory_HeckeSplitRow_heckeCharTie_of_tied
import Theorems.hex_3b.hex_36.Thm_GlobalTheory_HeckeSplitRow_heckeSplitOne_of_tie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RowClose
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open Polynomial NumberField IsDedekindDomain
namespace GlobalTheory.RowClose
namespace _root_.GlobalTheory.RowClose
theorem _root_.solution : ∀ (D : _root_.Formalism.BasicNotions.D7) (C : _root_.Formalism.L2.Host.CharFrame D)
    (nch : _root_.Formalism.BasicNotions.NChoice D) (Tp : _root_.Formalism.L2.Host.TupTied D C nch), _root_.Formalism.L2.Host.NCharTied D C nch Tp →
    _root_.GlobalTheory.RowCopy.HeckeSplitOne D := by
  intro D C nch Tp T
  have h := _root_.GlobalTheory.HeckeSplitRow.heckeSplitOne_of_tie D.nd D.naut
    (_root_.GlobalTheory.HeckeSplitRow.heckeCharTie_of_tied T)
  unfold _root_.GlobalTheory.ThetaExh.HeckeSplitOne at h
  exact h
end _root_.GlobalTheory.RowClose
end GlobalTheory.RowClose
