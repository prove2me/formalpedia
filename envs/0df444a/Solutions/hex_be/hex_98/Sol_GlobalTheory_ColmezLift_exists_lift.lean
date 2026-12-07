-- Prove2me | solution 1 for GlobalTheory.ColmezLift.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:49.572642+00:00
-- url     : https://prove2.me/submissions/f449e19f-8f8f-4956-a791-06146ad7c072

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_63.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusLiftLubinTate
import Theorems.hex_e2.hex_af.Thm_GlobalTheory_ColmezLift_exists_fix
import Theorems.hex_82.hex_e9.Thm_GlobalTheory_AinfK_dvd_frobq_sub
import Theorems.hex_d7.hex_59.Thm_GlobalTheory_AinfK_frobq_bijective
import Theorems.hex_4a.hex_a2.Thm_GlobalTheory_AinfK_frobq_inO
import Theorems.hex_31.hex_56.Thm_GlobalTheory_AinfK_red_eq_iff
import Theorems.hex_de.hex_5e.Thm_GlobalTheory_AinfK_red_teich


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
open GlobalTheory GlobalTheory.ColmezLift
variable {A : Type} [CommRing A]
open GlobalTheory.AinfK
namespace GlobalTheory.ColmezLift
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (π : ↥(OL K)), Irreducible π → ∀ x : OCb l,
    ∃ ω : AK K, red K ω = x ∧ frobq K ω = inO K π * ω + ω ^ l ^ fK K := by
  intro l _ K π hπ x
  haveI := complete_pi hπ
  obtain ⟨ω, h1, h2⟩ := exists_fix (inO K π) l (Ideal.mem_span_singleton.2 (dvd_l hπ)) (fK K)
    (NeZero.pos (fK K)) (RingEquiv.ofBijective (frobq K) (frobq_bijective K)) (frobq_inO K π)
    (dvd_frobq_sub hπ) (inA K (WittVector.teichmuller l x))
  exact ⟨ω, ((red_eq_iff hπ _ _).2 h1).trans (red_teich x), h2⟩
end GlobalTheory.ColmezLift
