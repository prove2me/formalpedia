-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.rep_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:18:08.807988+00:00
-- url     : https://prove2.me/submissions/fcd50ede-2c5b-47d9-a1e4-d2a47e241736

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution (x : Gf) : ∃ h ∈ D.H, D.rep (show D.Om from (x : Gf ⧸ D.H)) = x * h := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul D.H x
  exact ⟨h, h.2, hh⟩
end UpperTheory.Esk.HeightsOnQuotientLemmas
