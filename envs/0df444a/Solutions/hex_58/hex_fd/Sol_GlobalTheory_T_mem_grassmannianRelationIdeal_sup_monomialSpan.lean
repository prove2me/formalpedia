-- Prove2me | solution 1 for GlobalTheory.T.mem_grassmannianRelationIdeal_sup_monomialSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:08:45.41394+00:00
-- url     : https://prove2.me/submissions/d9bf4b9d-5522-4822-a97a-e42a0b9db413

import Mathlib
import Definitions.hex_16.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemGrassmannianRelationIdealSupMonomialSpan
import Mathlib
import Definitions.hex_78.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RenVar
import Definitions.hex_d4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemGrassmannianRelationIdealSupMonomialSpanStatement
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_cf.hex_8f.Thm_GlobalTheory_GrassTop_mem_rel_sup_span_low_or_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ) (h : MvPolynomial (Bool × ℕ) ℝ), h ∈ (GlobalTheory.GrassTop.J p q).restrictScalars ℝ ⊔ Submodule.span ℝ (GlobalTheory.GrassTop.basis p q) := by
  first | exact @GlobalTheory.GrassTop.mem_rel_sup_span_low_or_top | exact GlobalTheory.GrassTop.mem_rel_sup_span_low_or_top | (intros; apply GlobalTheory.GrassTop.mem_rel_sup_span_low_or_top <;> assumption)
end _root_.GlobalTheory.T
