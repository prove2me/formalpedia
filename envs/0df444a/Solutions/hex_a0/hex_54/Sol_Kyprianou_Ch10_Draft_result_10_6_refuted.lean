-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_6_refuted
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T19:50:27.101621+00:00
-- url     : https://prove2.me/submissions/29d17c75-d2b8-4d21-97be-73db86e927e9

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_5b.hex_ee.Thm_Kyprianou_Ch10_LampertiRepair_actual_driver_pair_for_reverse_lamperti
import Theorems.hex_b3.hex_5a.Thm_Kyprianou_Ch10_Draft_model_csbp_v1
import Theorems.hex_8b.hex_20.Thm_Kyprianou_Ch10_Grey_original106_fails_for_any_supercritical_witness
import Theorems.hex_de.hex_b0.Thm_Kyprianou_Ch10_Round33_concrete_supercritical_mechanism
import Theorems.hex_14.hex_59.Thm_Kyprianou_Ch10_Round33_concrete_grey_tail_finite
import Theorems.hex_ec.hex_de.Thm_Kyprianou_Ch10_Round33_product_killing_bridge

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity extinctionProbability)

namespace Kyprianou.Ch10.Round33
theorem printed_corollary_10_6_is_false :
    ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_6 := by
  obtain ⟨T, hk, hpsi, hg, hsup⟩ :=
    Kyprianou.Ch10.Round33.concrete_supercritical_mechanism
  obtain ⟨Ω, m, D, Q, X, hconj⟩ :=
    Kyprianou.Ch10.LampertiRepair.actual_driver_pair_for_reverse_lamperti T
  letI : MeasurableSpace Ω := m
  rcases hconj with ⟨hQ, hne, hD, hLap, hQkill, hXlaw, hXpath, hXlevy, hXmeas,
    hIndep, hKilled, hExp0, hmono⟩
  have hExpAll : ∀ x : Time, 0 < x →
      Killing.HasExponentialKilling (X.law (x : ℝ)) Prod.snd T.killing := by
    intro x hx
    rw [hXlaw (x : ℝ)]
    exact Kyprianou.Ch10.Round33.product_killing_bridge (D.law (x : ℝ)) Q
      T.killing (D.probability (x : ℝ)) hQ hQkill
  obtain ⟨Y, hBranch, hMarkov, hCadlag, hIdent, hLawEq, hPath⟩ :=
    Kyprianou.Ch10.Draft.model_csbp_v1 (Ω × Mass) X Prod.snd
      T measurable_snd hXlevy hIndep hKilled hExpAll
  have hG : GreyAtInfinity T :=
    Kyprianou.Ch10.Round33.concrete_grey_tail_finite T hk hpsi
  exact Kyprianou.Ch10.Grey.original106_fails_for_any_supercritical_witness Y T hIdent hk hg hG hsup

end Kyprianou.Ch10.Round33

theorem solution :
    ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_6 := by
  exact Kyprianou.Ch10.Round33.printed_corollary_10_6_is_false
