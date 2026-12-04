-- Prove2me | solution 1 for GlobalTheory.TateTopCompare.coreClause_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:59:33.280156+00:00
-- url     : https://prove2.me/submissions/fbf5b6f6-3156-44ce-9bee-e1ae763c996c

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Theorems.hex_61.hex_81.Thm_GlobalTheory_TateTopCompare_clause_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateTopCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K : FinExt l)
namespace GlobalTheory.TateTopCompare
theorem _root_.solution (LL : FinExt l) : CoreClause P K LL ↔ TateLocalDualityDegreeTwoAt P K LL := by
  have h := clause_iff P K (O := ↥(OL LL)) Subtype.val_injective LL AlgEquiv.refl
    fun x => ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  exact ⟨fun H => (h _ rfl).1 (H (intLattice P K LL) rfl), fun H L1 hL => (h L1 hL).2 H⟩
end GlobalTheory.TateTopCompare
