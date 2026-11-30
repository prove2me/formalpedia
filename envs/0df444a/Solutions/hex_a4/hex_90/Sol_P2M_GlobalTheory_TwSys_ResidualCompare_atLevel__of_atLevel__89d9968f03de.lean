-- Prove2me | solution 1 for P2M_GlobalTheory_TwSys_ResidualCompare_atLevel__of_atLevel__89d9968f03de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:27.987139+00:00
-- url     : https://prove2.me/submissions/5162f2b9-ddcc-43e3-bb4b-eba3e7a21edb

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualBoundAdmissible
import Definitions.hex_d2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfBoundOnSets
import Theorems.hex_3f.hex_da.Thm_GlobalTheory_TwSys_ResidualCompare_exists_isQ
import Theorems.hex_bf.hex_18.Thm_GlobalTheory_TwSys_ResidualCompare_not_goodChar_one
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
theorem _root_.solution {i : X.Tw} {T : Set (X.Sig i)} {R n M : ℕ} (hM : 1 ≤ M) (h : AtLevel₁ bkP i T R n M) :
    AtLevel₂ bkP i T R n M := by
  classical
  intro H S d hd z hz H' ho hn A
  let d' : PlE D.host → (GE N →* Multiplicative (ZMod (X.l i ^ M))) := fun P => if AdmPl H S P then d P else 1
  have hd' : AdmFam X i M H S d' := by
    refine ⟨hd.1, hd.2.1, hd.2.2.1, fun P h1 h2 h3 => ?_⟩
    have : d' P = d P := if_pos ⟨h1, h2, h3⟩
    rw [this]
    exact hd.2.2.2 P h1 h2 h3
  obtain ⟨P, h2, h3, h5⟩ := h H S d' hd' z hz H' ho hn A
  have hadm : ∀ q, AdmPl H S (P q) := by
    intro q
    by_contra hq
    have h6 : GoodChar X i M (P q) (d' (P q)) := h2.2.2 q
    have : d' (P q) = 1 := if_neg hq
    rw [this] at h6
    exact not_goodChar_one i hM _ h6
  have he : (fun q => d' (P q)) = fun q => d (P q) := funext fun q => if_pos (hadm q)
  rw [he] at h2 h3 h5
  obtain ⟨Q, hQ⟩ := exists_isQ P
  refine ⟨P, Q, hadm, h2, h3, hQ, fun s hs a Φ hΦ F hF => ?_⟩
  obtain ⟨m, hm, hu⟩ := h5 s hs Q hQ a Φ hΦ F hF
  exact ⟨m, hm, (addVal_le_zero_iff _).1 hu⟩
end GlobalTheory.TwSys.ResidualCompare
