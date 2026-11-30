-- Prove2me | solution 1 for P2M_GlobalTheory_TwSys_ResidualCompare_atLevel__of_atLevel__814b1a81ae09
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:18:03.940256+00:00
-- url     : https://prove2.me/submissions/d3152fde-91bf-494e-942f-b941e1283fa8

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualBoundAdmissible
import Definitions.hex_d2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfBoundOnSets
import Theorems.hex_0c.hex_81.Thm_GlobalTheory_TwSys_ResidualCompare_isQ_unique
import Theorems.hex_40.hex_8b.Thm_GlobalTheory_TwSys_ResidualCompare_addVal_le_zero_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open GlobalTheory.IndefiniteRowSideFullHecke.ResidualBoundAdmissible
open GlobalTheory GlobalTheory.TwSys GlobalTheory.TwSys.ResidualCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (bkP : BKPh X)
namespace GlobalTheory.TwSys.ResidualCompare
theorem _root_.solution {i : X.Tw} {T : Set (X.Sig i)} {R n M : ℕ} (h : AtLevel₂ bkP i T R n M) :
    AtLevel₁ bkP i T R n M := by
  intro H S d hd z hz H' ho hn A
  obtain ⟨P, Q, -, h2, h3, h4, h5⟩ := h H S d hd z hz H' ho hn A
  refine ⟨P, h2, h3, fun s hs Q' hQ' a Φ hΦ F hF => ?_⟩
  obtain rfl := isQ_unique h4 hQ'
  obtain ⟨m, hm, hu⟩ := h5 s hs a Φ hΦ F hF
  exact ⟨m, hm, (addVal_le_zero_iff _).2 hu⟩
end GlobalTheory.TwSys.ResidualCompare
