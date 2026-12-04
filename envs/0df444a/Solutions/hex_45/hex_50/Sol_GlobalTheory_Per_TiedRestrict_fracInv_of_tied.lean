-- Prove2me | solution 1 for GlobalTheory.Per.TiedRestrict.fracInv_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:49:47.176163+00:00
-- url     : https://prove2.me/submissions/a902ceb8-1366-4ca3-bd1d-1ef356405807

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdaptedOfSurjective
import Definitions.hex_36.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioInvariantInK0Statement
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanDOfFixed
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Theorems.hex_c8.hex_8a.Thm_GlobalTheory_T_ratio_invariant_in_K0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.TiedRestrict
open GlobalTheory.RegularRing GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
namespace GlobalTheory.Per.TiedRestrict
theorem _root_.solution (T : LocTied l P AI) (K : FinExt l) : FracInv (P.PD K) := by
  intro x y hx h
  refine GlobalTheory.T.ratio_invariant_in_K0 l P AI T K y x hx fun g hg => ?_
  have h1 := h ⟨g, hg⟩
  have e : ∀ z, (P.PD K).actB ⟨g, hg⟩ z = P.actQ g z := fun z => P.PD_actB K ⟨g, hg⟩ z
  rw [e, e] at h1
  rw [mul_comm, h1, mul_comm]
end GlobalTheory.Per.TiedRestrict
