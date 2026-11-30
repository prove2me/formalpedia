-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.kept_levels_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:35:59.202208+00:00
-- url     : https://prove2.me/submissions/169c784f-04ac-4f7a-adac-1127fa227a49

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
import Theorems.hex_73.hex_d3.Thm_Formalism_MainNotions_ColumnSystems_Pf_pair_level
import Theorems.hex_9c.hex_29.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_of_explicit
import Theorems.hex_e5.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_std_of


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
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : KeptLevelsBeyond :=
  TransportedAlt.of_explicit (fun _ => 1) (fun _ _ => 1) (fun Cc _ CE1 CE2 _ => T2 CE1 CE2 Cc 1)
    fun C0 _ _ _ _ _ CE1 CE2 _ _ hCc hC0 _ h1 h2 _ _ _ _ _ _ _ _ _ t1 t2 t3 t4 t5 => by
      intro X _ hD hI hc j m _ _ rz ry _ t ht
      have hs := std_of hCc hC0 h1 h2 le_rfl t1 t2 t3 t4 t5 hD hI hc
      have hk : 0 < X.k := by unfold Loc.k; positivity
      have hLa : X.La C0 ≤ X.k := by
        have a1 := hs.LaN
        have a2 := hs.N2
        have a3 := hs.La1
        nlinarith
      have hB : (0 : ℝ) ≤ ((X.seg C0 CE1 CE2 j).bPlus : ℝ) := Nat.cast_nonneg _
      have hjp : t.2.2 ≤ (X.seg C0 CE1 CE2 j).bPlus := by
        refine le_trans ht.2 (Nat.floor_le_of_le ?_)
        rw [div_le_iff₀ hk]
        nlinarith
      exact pair_level X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) m rz ry _ t.1 t.2.1 t.2.2
        ht.1.1 hjp
end Formalism.MainNotions.ColumnSystems.Pf
