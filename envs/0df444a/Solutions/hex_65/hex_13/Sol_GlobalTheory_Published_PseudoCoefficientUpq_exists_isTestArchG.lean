-- Prove2me | solution 1 for GlobalTheory.Published.PseudoCoefficientUpq.exists_isTestArchG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:46:57.241782+00:00
-- url     : https://prove2.me/submissions/c93de6ec-c18d-48c5-9c5c-d059dde9ab18

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Theorems.hex_80.hex_eb.Thm_GlobalTheory_Published_PseudoCoefficientUpq_of_isDS
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_25.hex_cb.Thm_GlobalTheory_Orb_exists_isTestArchG
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Orb GlobalTheory.AdelicU Formalism.MainNotions.S
noncomputable section
open GlobalTheory GlobalTheory.Published
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult NumberField
namespace GlobalTheory.Published
namespace PseudoCoefficientUpq
theorem _root_.solution (hP : PseudoCoefficientUpq) {D : D7} {V : HSp D}
    {S : D.what₂.Tau → SPar} (M : DSModel V S) (μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w))
    [∀ w, (μa w).IsHaarMeasure] : ∃ fa, IsTestArchG M μa fa :=
  GlobalTheory.Orb.exists_isTestArchG M (fun ρ =>
    have ⟨f, hf⟩ := hP.of_isDS (M.ds ρ) (Formalism.REAL.muG _)
    ⟨Formalism.REAL.muG _, inferInstance, f, hf.2⟩) μa
end PseudoCoefficientUpq
end GlobalTheory.Published
