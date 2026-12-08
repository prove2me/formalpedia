-- Prove2me | solution 3 for ZhangYeung.FWitness_eq_cast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:08.573649+00:00
-- url     : https://prove2.me/submissions/25ea3f5b-411a-40d5-b65f-da9c2f5e65f7

module
public import Definitions.hex_4c.hex_8b.Def_LeanPool_ZhangYeungInequality_EntropyRegion
public import Definitions.hex_c8.hex_43.Def_LeanPool_ZhangYeungInequality_Theorem3
public import Definitions.hex_a5.hex_bf.Def_LeanPool_ZhangYeungInequality_Theorem4
set_option autoImplicit true
@[expose] public section
public section
open ZhangYeung
open MeasureTheory ProbabilityTheory
open scoped Topology ZhangYeungPFR
universe u
theorem solution (S : Finset (Fin 4)) :
    FWitness S = (FWitnessℚ S : ℝ) := by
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
