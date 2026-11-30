-- Prove2me | solution 1 for Psi.psi_isValid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T23:58:00.281429+00:00
-- url     : https://prove2.me/submissions/9bd47491-c236-47db-a7b7-c2efc20c97f4

import Definitions.hex_5d.hex_d4.Def_RequestProject_Psi_Inverse
import Definitions.hex_42.hex_76.Def_RequestProject_Psi_Bijection
import Theorems.hex_b7.hex_6a.Thm_Psi_psi_valid_head

set_option autoImplicit true
open Psi
namespace Psi
theorem _root_.solution (π : List Bool) (hd : IsDyck π) (hne : π ≠ []) :
    IsValid (psiPath π).1 (psiPath π).2 :=
  (psi_valid_head π hd hne).1
end Psi
