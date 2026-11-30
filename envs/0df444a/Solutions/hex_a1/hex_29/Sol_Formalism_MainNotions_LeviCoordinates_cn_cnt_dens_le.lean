-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_cnt_dens_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:42:35.840145+00:00
-- url     : https://prove2.me/submissions/79238afa-8430-41a8-8bb6-8ab7c1f6f966

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_de.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnDensNonneg
import Theorems.hex_0f.hex_07.Thm_Formalism_MainNotions_LeviCoordinates_cn_sum_dim
import Theorems.hex_de.hex_74.Thm_Formalism_MainNotions_LeviCoordinates_cn_la_mem
import Theorems.hex_18.hex_3d.Thm_Formalism_HermitianLatticeCounting_Final_S7_dimIdentity
import Theorems.hex_6d.hex_38.Thm_Formalism_HermitianLatticeCounting_Final_S7_nearProduct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Finset
open scoped ENNReal
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {a : ℕ} (j : Fin a → ℕ) (n0 f n q : ℕ) (de : ℝ) (hn : n0 + 2 * ∑ x, j x = n) (hq : ∑ x, j x ≤ q)
    (hde : 0 ≤ de) (hsm : de * q * n * f ≤ 1 / 100) {t : Fin a → ℝ} (ht : t ∈ cn_Reg a) :
    cn_cnt j n0 f de t * cn_dens j n0 f t ≤ 2 := by
  refine Formalism.HermitianLatticeCounting.Final.S7.nearProduct (cn_Root a) (cn_la t) (cn_dim j n0) n q (∑ x, j x) f de 12 (cn_la_mem ht) hde
    (by norm_num) (by norm_num) ?_ hq hsm
  rw [cn_sum_dim, ← hn]
  exact (Formalism.HermitianLatticeCounting.Final.S7.dimIdentity a j n0).2.1
end Formalism.MainNotions.LeviCoordinates
