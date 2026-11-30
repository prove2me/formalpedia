-- Prove2me | solution 1 for Formalism.MainNotions.KTwoCosetCount.lab_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:09:28.331978+00:00
-- url     : https://prove2.me/submissions/3509c45b-6cb2-4cee-bdfd-df40c6633a96

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
import Definitions.hex_72.hex_32.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoCosetCount
import Theorems.hex_ad.hex_3c.Thm_Formalism_MainNotions_KTwoCosetCount_leadMinorE_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KTwoCosetCount
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.KTwoCosetCount
theorem _root_.solution (hMI : KTwoMinorIntegrality.MinorInt) (X : TermTie D) {u : D.what₂.Word} (hT : LatticeIndexAndWeightTheory.TieOK X u)
    (t : D.s.Term u u) {j : ℕ} (hj : j ≤ D.R.rS) (htj : LatticeIndexAndWeightTheory.jOf X t = j) :
    (∀ l, IsIntegral ℤ (KappaEndpoints.k2lab X t l)) ∧ (∀ l, j < l → KappaEndpoints.k2lab X t l = 0) ∧
      KappaEndpoints.k2lab X t 0 = 1 := by
  refine ⟨fun l => ?_, fun l hl => ?_, ?_⟩
  · unfold KappaEndpoints.k2lab
    split_ifs with h
    · exact hMI D X u t (hT.1 t) l (by omega)
    · exact isIntegral_zero
  · unfold KappaEndpoints.k2lab
    rw [if_neg (by omega)]
  · unfold KappaEndpoints.k2lab
    rw [if_pos (Nat.zero_le _)]
    exact leadMinorE_zero _
end Formalism.MainNotions.KTwoCosetCount
