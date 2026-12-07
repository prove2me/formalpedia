-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.original106_fails_for_any_supercritical_witness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:19:39.720823+00:00
-- url     : https://prove2.me/submissions/c6e78b5e-59c3-441f-8e02-702bc034ec01

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_e0.hex_d9.Thm_Kyprianou_Ch10_Grey_atomless_zero_insertion_preserves_all_marginals

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity extinctionProbability)

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hY : HasIdentifiedMechanism Y T)
    (hk : T.killing = 0) (hg : MechanismGrows T) (hG : GreyAtInfinity T)
    (hs : SupercriticalMechanism (Mechanism.psi T)) :
    ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_6 := by
  intro H
  obtain ⟨V,hV,_,hExt⟩ :=
    Kyprianou.Ch10.Grey.atomless_zero_insertion_preserves_all_marginals Y T hY
  have hv := H (Ω × ℝ) (inferInstance : MeasurableSpace (Ω × ℝ)) V T
  have hf := (hv hV hk hg hG).2 hs 1 zero_lt_one
  rw [hExt] at hf
  exact (lt_irrefl _) hf
