-- Prove2me | solution 1 for Erdos274.Chamber.seven_dvd_of_meet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:08.255856+00:00
-- url     : https://prove2.me/submissions/e3436de9-65be-4702-b1b2-66623df2f889

module
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Theorems.hex_68.hex_15.Thm_Erdos274_Chamber_dvd_of_meet_of_prime

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Chamber
open QuotientShadow SevenJoin
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
namespace Erdos274.Chamber
theorem _root_.solution {j k : κ} {δ : G ⧸ F} (hj : loc C F j = 7)
    (hδj : δ ∈ shadow C F j) (hδk : δ ∈ shadow C F k) : 7 ∣ loc C F k :=
  dvd_of_meet_of_prime C F (by norm_num) hj hδj hδk
end Erdos274.Chamber
