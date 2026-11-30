-- Prove2me | solution 1 for ThreeSum.LightBandCandidatesTable.meets_segment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:23:39.997929+00:00
-- url     : https://prove2.me/submissions/9cac1f8c-7703-42e3-92f7-22fed480ee50

import Definitions.hex_a8.hex_1a.Def_Submission_ThreeSum_LightBandCandidatesRow
import Definitions.hex_78.hex_ce.Def_Submission_ThreeSum_BandCandidateRowsMemory
import Definitions.hex_94.hex_03.Def_Submission_ThreeSum_LightBandCandidatesTable
import Definitions.hex_64.hex_60.Def_WeightedCache3SUM_Alias_66a9a0be433f5f2b
import Theorems.hex_0d.hex_4d.Thm_Light_Ends_mono
import Theorems.hex_7f.hex_25.Thm_Light_Meets_mono
import Theorems.hex_7e.hex_a9.Thm_Light_SameOn_mono
import Theorems.hex_f9.hex_af.Thm_Light_SameOutside_mono
import Definitions.hex_ad.hex_5f.Def_WeightedCache3SUM_Alias_68aebfd4f850b67e
import Definitions.hex_4c.hex_b6.Def_WeightedCache3SUM_Alias_be05f096c8d0157a
import Definitions.hex_da.hex_65.Def_WeightedCache3SUM_Alias_887023f6a62327ec
import Definitions.hex_f8.hex_33.Def_WeightedCache3SUM_Alias_4c62aff33317338c
import Definitions.hex_1a.hex_d1.Def_WeightedCache3SUM_Alias_d9563e39a04084e5
import Definitions.hex_46.hex_70.Def_WeightedCache3SUM_Alias_f2e191e7f7b92ebc
import Definitions.hex_f4.hex_a7.Def_WeightedCache3SUM_Alias_9c326f345c0ba28d
import Definitions.hex_92.hex_3d.Def_WeightedCache3SUM_Alias_d7235e9f603abd3f
import Definitions.hex_d9.hex_23.Def_WeightedCache3SUM_Alias_cd0e44d57dc54f82
import Definitions.hex_70.hex_43.Def_WeightedCache3SUM_Alias_54cf43efc96d8adf
import Definitions.hex_cd.hex_d7.Def_WeightedCache3SUM_Alias_eb65baeba73fd57c
import Definitions.hex_36.hex_a6.Def_WeightedCache3SUM_Alias_3b3552e2795ab46d
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_e2.hex_26.Def_WeightedCache3SUM_Alias_d061ef657958844a
import Definitions.hex_0e.hex_d6.Def_WeightedCache3SUM_Alias_aeb4de5e6b301b55
import Theorems.hex_8f.hex_c2.Thm_ThreeSum_LightScaleArray_meets
set_option autoImplicit false
open ThreeSum ThreeSum.LightBandCandidatesTable
open Light BandCandidateRows
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {src dst m n U : ℕ} {f : ℕ → ℕ → ℕ}
namespace ThreeSum.LightBandCandidatesTable
theorem _root_.solution {pMain pRow pCell : ℕ} (mode : Mode) (hmain : P[pMain]? = some (body pRow))
    (hrow : P[pRow]? = some (LightBandCandidatesRow.body pCell))
    (hcell : P[pCell]? = some (LightBandCandidatesCell.body mode)) (hw : (lim.space : ℤ) ≤ lim.word)
    (hd : d + 1 < lim.depth) (hsrc : src + m * n ≤ dst) (hspace : dst + 4 * (m * n) ≤ lim.space)
    (hword : ((U + 10 : ℕ) : ℤ) ≤ lim.word) (hm : m ≤ U) (hn : n ≤ U) (hf : ∀ i < m, ∀ j < n, f i j ≤ U)
    (hread : ∀ i < m, ∀ j < n, μ (src + i * n + j) = (f i j : ℤ)) :
    Meets lim P pMain d [src, dst, m, n] μ (time m n)
      (fun _ ν =>
        Seg ν dst (cells (rect m n (fun i j => make mode i j (f i j)))) ∧ SameOutside μ ν dst (4 * (m * n))) :=
  (meets mode hmain hrow hcell hw hd hsrc hspace hword hm hn hf hread).mono le_rfl (fun _ _ h => ⟨seg_rect _ h.1, h.2⟩)
end ThreeSum.LightBandCandidatesTable
