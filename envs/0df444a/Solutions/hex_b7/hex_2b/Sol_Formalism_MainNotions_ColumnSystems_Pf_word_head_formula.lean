-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.word_head_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:05:57.165146+00:00
-- url     : https://prove2.me/submissions/333c1e29-2c0f-42e1-ae12-f608f77c7065

import Definitions.hex_4f.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialWeightedHomogeneous
import Definitions.hex_b7.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SymFamilyWordEqHeadMulMonomial
import Theorems.hex_3a.hex_3b.Thm_Formalism_MainNotions_ColumnSystems_Pf_lifted_block_generator
import Theorems.hex_8d.hex_76.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioD_Eplus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
attribute [local instance] ColSys.fin
variable {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] {O : Type} [CommRing O] [IsDomain O] {β : GlobalTheory X}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (L : LvDat C0 CE1 CE2 mu X β) (j : Fin (numSeg X.TT))
    (G : MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)) :
    L.head O j (L.lv j) G = (∏ i, EhatT O X (l2x C0 CE1 CE2 mu X β j i) (l2P C0 CE1 CE2 mu X β j i) ^ L.lv j i) *
      hTop O X (topEnd X j) ^ L.jp j * ioD O C0 CE1 CE2 mu X β j (rename (chainEmb _ X.m _) G) := by
  unfold LvDat.head
  rw [map_mul, map_mul, map_prod, map_pow, ioD_Eplus]
  congr 2
  exact Finset.prod_congr rfl fun i _ => by rw [map_pow, lifted_block_generator]
end Formalism.MainNotions.ColumnSystems.Pf
