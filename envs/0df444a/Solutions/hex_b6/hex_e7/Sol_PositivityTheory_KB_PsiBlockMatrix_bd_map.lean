-- Prove2me | solution 1 for PositivityTheory.KB.PsiBlockMatrix.bd_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:10:38.604712+00:00
-- url     : https://prove2.me/submissions/9acaea93-821d-4a17-a074-540cc88dcf74

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_b2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveSubmatrices_GlobalTheory
import Definitions.hex_c6.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveSubmatrices_PrimPush

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix UpperTheory.V.KL
open scoped Kronecker
open PositivityTheory PositivityTheory.KB
open PositivityTheory.KB.PsiBlockMatrix
variable {G H : Type} [Group G] [Group H]
namespace PositivityTheory.KB.PsiBlockMatrix
theorem _root_.solution (hC : SChain) (f : G →* H) {k : ℕ} {w : Chn G (k + 1)} (hw : IsBd w) :
    IsBd (cmap f (k + 1) w) := by
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hw
  exact LinearMap.mem_range.2 ⟨cmap f (k + 2) x, hC.2.1 G H f (k + 1) x⟩
end PositivityTheory.KB.PsiBlockMatrix
