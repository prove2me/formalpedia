-- Prove2me | solution 3 for BayesianPersuasion.Examples.prosecutor_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:21:50.01277+00:00
-- url     : https://prove2.me/submissions/274f1a28-9d07-4140-a502-e8c03d615464

module
public import Definitions.hex_e4.hex_77.Def_BayesianPersuasion_Theorems
public import Definitions.hex_fb.hex_f4.Def_BayesianPersuasion_Examples
set_option autoImplicit true
@[expose] public section
public section
open BayesianPersuasion BayesianPersuasion.Examples
open Set Finset
attribute [local instance] BayesianPersuasion.Examples._p2m_local_instance_545c504162_17
theorem solution (ω : Fin 2) : Continuous (fun a => prosecutor a ω) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold prosecutor; first | fun_prop | continuity | measurability | simp_all | aesop)
