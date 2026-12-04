-- Prove2me | solution 1 for GlobalTheory.Published.FontaineBcris.of_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:57:34.951779+00:00
-- url     : https://prove2.me/submissions/719a9021-cfc0-4689-9d10-b5f1da9bc91c

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_6b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLaws
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_3f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisOneSubFrobeniusSurjective
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Theorems.hex_f1.hex_24.Thm_GlobalTheory_Published_FontaineBcris_filZero_of_onto
import Theorems.hex_af.hex_86.Thm_GlobalTheory_MemLoc_ULaws_u_laws
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_MemLoc_one_sub_phi_onto
import Theorems.hex_dd.hex_e9.Thm_GlobalTheory_MemLoc_phiB_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.FontaineBcris
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Published.FontaineBcris
theorem _root_.solution (h : ∀ (l : ℕ) [Fact l.Prime] (C : Core l),
    C.TensorInj ∧ C.Fund ∧ C.FundOnto ∧ C.Regular) : FontaineBcris := fun l _ C =>
  ⟨(h l C).1, phiB_injective l, (ULaws.u_laws l C).2.2.2.1, (h l C).2.1,
    filZero_of_onto (one_sub_phi_onto l C) (h l C).2.2.1, (h l C).2.2.1, (h l C).2.2.2⟩
end GlobalTheory.Published.FontaineBcris
