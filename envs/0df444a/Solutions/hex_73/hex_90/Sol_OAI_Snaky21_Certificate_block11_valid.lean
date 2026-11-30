-- Prove2me | solution 1 for OAI.Snaky21.Certificate.block11_valid
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-10-09T08:54:46.828693+00:00
-- url     : https://prove2.me/submissions/44dbdbca-0d15-4785-b48f-cf20d677bc79

import Definitions.hex_3d.hex_91.Def_Snaky21Data11
import Theorems.hex_a5.hex_42.Thm_OAI_Snaky21_Certificate_block11_part00_valid
import Theorems.hex_38.hex_ec.Thm_OAI_Snaky21_Certificate_block11_part01_valid
import Theorems.hex_40.hex_fe.Thm_OAI_Snaky21_Certificate_block11_part02_valid
import Theorems.hex_30.hex_19.Thm_OAI_Snaky21_Certificate_block11_part03_valid
import Theorems.hex_5b.hex_a7.Thm_OAI_Snaky21_Certificate_block11_part04_valid
import Theorems.hex_53.hex_5c.Thm_OAI_Snaky21_Certificate_block11_part05_valid
import Theorems.hex_7e.hex_26.Thm_OAI_Snaky21_Certificate_block11_part06_valid
import Theorems.hex_8e.hex_78.Thm_OAI_Snaky21_Certificate_block11_part07_valid
import Theorems.hex_18.hex_88.Thm_OAI_Snaky21_Certificate_block11_part08_valid
import Theorems.hex_41.hex_7a.Thm_OAI_Snaky21_Certificate_block11_part09_valid
import Theorems.hex_22.hex_ce.Thm_OAI_Snaky21_Certificate_block11_part10_valid
import Theorems.hex_fe.hex_8c.Thm_OAI_Snaky21_Certificate_block11_part11_valid
import Theorems.hex_2a.hex_09.Thm_OAI_Snaky21_Certificate_block11_part12_valid
import Theorems.hex_16.hex_54.Thm_OAI_Snaky21_Certificate_block11_part13_valid
import Theorems.hex_b6.hex_5b.Thm_OAI_Snaky21_Certificate_block11_part14_valid
import Theorems.hex_99.hex_ea.Thm_OAI_Snaky21_Certificate_block11_part15_valid
import Theorems.hex_c0.hex_70.Thm_OAI_Snaky21_Certificate_block11_part16_valid
import Theorems.hex_37.hex_06.Thm_OAI_Snaky21_Certificate_block11_part17_valid
import Theorems.hex_10.hex_14.Thm_OAI_Snaky21_Certificate_block11_part18_valid
import Theorems.hex_55.hex_a8.Thm_OAI_Snaky21_Certificate_block11_part19_valid
import Theorems.hex_22.hex_23.Thm_OAI_Snaky21_Certificate_block11_part20_valid
import Theorems.hex_65.hex_0b.Thm_OAI_Snaky21_Certificate_block11_part21_valid
import Theorems.hex_23.hex_7f.Thm_OAI_Snaky21_Certificate_block11_part22_valid
import Theorems.hex_ba.hex_73.Thm_OAI_Snaky21_Certificate_block11_part23_valid
open OAI.Snaky21 OAI.SnakyPrototype OAI.Snaky21.Certificate

theorem solution : Valid card_704 ∧ Valid card_705 ∧ Valid card_706 ∧ Valid card_707 ∧ Valid card_708 ∧ Valid card_709 ∧ Valid card_710 ∧ Valid card_711 ∧ Valid card_712 ∧ Valid card_713 ∧ Valid card_714 ∧ Valid card_715 ∧ Valid card_716 ∧ Valid card_717 ∧ Valid card_718 ∧ Valid card_719 ∧ Valid card_720 ∧ Valid card_721 ∧ Valid card_722 ∧ Valid card_723 ∧ Valid card_724 ∧ Valid card_725 ∧ Valid card_726 ∧ Valid card_727 ∧ True :=
  ⟨block11_part00_valid.1, block11_part01_valid.1, block11_part02_valid.1, block11_part03_valid.1, block11_part04_valid.1, block11_part05_valid.1, block11_part06_valid.1, block11_part07_valid.1, block11_part08_valid.1, block11_part09_valid.1, block11_part10_valid.1, block11_part11_valid.1, block11_part12_valid.1, block11_part13_valid.1, block11_part14_valid.1, block11_part15_valid.1, block11_part16_valid.1, block11_part17_valid.1, block11_part18_valid.1, block11_part19_valid.1, block11_part20_valid.1, block11_part21_valid.1, block11_part22_valid.1, block11_part23_valid.1, True.intro⟩
