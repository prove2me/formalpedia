-- Prove2me | solution 1 for ThreeSum.WeightedNearEnumeration.words_nodup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:10:32.851771+00:00
-- url     : https://prove2.me/submissions/f819b3f5-0d11-4601-bbc3-770f787fb12a

import Definitions.hex_fd.hex_96.Def_Submission_Weighted_Addresses
import Definitions.hex_24.hex_fe.Def_Submission_Weighted_NearEnumeration
import Theorems.hex_40.hex_c2.Thm_ThreeSum_WeightedNearEnumeration_codes_eq_map
import Theorems.hex_26.hex_c5.Thm_ThreeSum_WeightedNearEnumeration_codes_strictly_sorted
import Theorems.hex_2e.hex_69.Thm_ThreeSum_TernaryAddresses_codes_eq_map
import Theorems.hex_e9.hex_0e.Thm_ThreeSum_TernaryAddresses_codes_strictly_sorted
import Theorems.hex_e8.hex_89.Thm_ThreeSum_WeightedAddresses_codes_eq_map
import Theorems.hex_af.hex_17.Thm_ThreeSum_WeightedAddresses_codes_strictly_sorted


set_option autoImplicit false
open ThreeSum ThreeSum.WeightedNearEnumeration
open ThreeSum.WeightedAddresses ThreeSum.WeightedEnumeration
namespace ThreeSum.WeightedNearEnumeration
theorem _root_.solution (qs : List ℕ) (D : ℕ) (hq : ∀ q ∈ qs, q < 3) :
    (words qs D).Nodup := by
  have hn : (codes qs D).Nodup := (codes_strictly_sorted qs D hq).imp (fun h => Nat.ne_of_lt h)
  rw [codes_eq_map] at hn
  exact List.Nodup.of_map code hn
end ThreeSum.WeightedNearEnumeration
