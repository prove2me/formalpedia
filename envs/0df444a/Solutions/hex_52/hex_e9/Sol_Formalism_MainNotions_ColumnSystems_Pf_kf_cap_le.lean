-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.kf_cap_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:35.008926+00:00
-- url     : https://prove2.me/submissions/42d30ac6-dec3-437c-90c6-5aaccc73ba7f

import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Theorems.hex_3d.hex_73.Thm_Formalism_MainNotions_ColumnSystems_Pf_kf_coarseA_le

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
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {s r p : ℕ} (S : SegData s) (b : SegBlock s r) (l : ℕ) :
    cap p S b l ≤ S.A0 p + ∑ i, (S.bTop i : ℤ) := by
  unfold cap
  gcongr with i
  split_ifs
  · have h1 := kf_coarseA_le (p := p) S b i
    omega
  · omega
end Formalism.MainNotions.ColumnSystems.Pf
