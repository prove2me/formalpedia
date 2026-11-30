-- Prove2me | solution 1 for BSLambda.LLL.Flag1.Active.card_bot_of_top_eq_some
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T01:02:31.892883+00:00
-- url     : https://prove2.me/submissions/c3629577-fc2d-4401-a72b-4be4c0669eb4

module
public import Definitions.hex_6b.hex_95.Def_LeanPool_BlockSpectralSensitivity_LLL_Asymmetric
public import Definitions.hex_3a.hex_ec.Def_LeanPool_BlockSpectralSensitivity_Construction_Basic
public import Definitions.hex_e0.hex_50.Def_LeanPool_BlockSpectralSensitivity_Numerics_Binomial
public import Definitions.hex_ed.hex_c3.Def_LeanPool_BlockSpectralSensitivity_LLL_Obstruction
public import Theorems.hex_92.hex_c4.Thm_BSLambda_LLL_Flag1_active_iff_of_top_eq_some

set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open BSLambda.LLL
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {r : ℕ}
open BSLambda.LLL.Flag1
omit [Fintype ι]
variable {F : Flag1 ι} {Arc : ι → ι → Bool} {a j : ι} {p : ι × ι}
open BSLambda.LLL.Flag1.Active
variable (hF : F.Active Arc)
include hF
namespace BSLambda.LLL.Flag1.Active
theorem _root_.solution (ha : F.top = some a) : F.bot.card = 3 :=
  ((active_iff_of_top_eq_some ha).1 hF).2.2.2.1
end BSLambda.LLL.Flag1.Active
