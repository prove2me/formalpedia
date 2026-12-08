-- Prove2me | solution 3 for Falmagne.Examples.deterministic_forward_zero_branch
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:07.947476+00:00
-- url     : https://prove2.me/submissions/ff04ff04-22a2-4057-9ec0-6653dae3d9eb

module
public import Definitions.hex_5f.hex_ad.Def_EconomicsNextProof_Conservation
public import Definitions.hex_89.hex_55.Def_EconomicsNextProof_Representation
public import Definitions.hex_44.hex_e9.Def_EconomicsNextProof_Falmagne
public import Definitions.hex_ac.hex_36.Def_EconomicsNextProof_Examples
set_option autoImplicit true
@[expose] public section
public section
open Falmagne Falmagne.Examples
open Finset EconomicsNextProof
theorem solution :
    rankingChoice forwardRanking univ (1 : Fin 4) = 0 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
