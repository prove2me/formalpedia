-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.non_supercritical_right_inverse_tends_to_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:11:19.640618+00:00
-- url     : https://prove2.me/submissions/025415ac-c50e-4a0c-bf5d-a5bac3c4d197

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_6c.hex_87.Thm_Kyprianou_Ch10_Grey_largest_mechanism_root_exists_and_tail_positive
import Theorems.hex_84.hex_61.Thm_Kyprianou_Ch10_Grey_positive_root_iff_supercritical
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.Grey

theorem solution (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hg : MechanismGrows T) (hn : ¬ SupercriticalMechanism (Mechanism.psi T)) :
    Tendsto (Progeny.rightInverse (Mechanism.psi T))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds 0) := by
  obtain ⟨r,_,hroot,hpos⟩ := largest_mechanism_root_exists_and_tail_positive T hk hg
  have hr : r = 0 := by
    by_contra H
    apply hn
    apply (positive_root_iff_supercritical T hk hg).mp
    rw [hroot,ENNReal.coe_pos]
    exact pos_iff_ne_zero.mpr H
  refine tendsto_order.2 ⟨fun a ha => (ha.not_ge bot_le).elim,?_⟩
  intro a ha
  obtain ⟨b,hb,hba⟩ := exists_between ha
  let θ : Time := b.toNNReal
  have hbtop : b ≠ ⊤ := hba.ne_top
  have hθM : (θ : Mass) = b := ENNReal.coe_toNNReal hbtop
  have hθ : r < θ := by rw [hr,← ENNReal.coe_pos,hθM]; exact hb
  have hp := hpos θ hθ
  let δ : Time := Real.toNNReal (Mechanism.psi T θ)
  have hδ : 0 < δ := Real.toNNReal_pos.mpr hp
  filter_upwards [Ioo_mem_nhdsGT hδ] with q hq
  rw [Progeny.rightInverse_positive _ _ hq.1.ne']
  have hrate : (q : ℝ) ≤ Mechanism.psi T θ := by
    have h := NNReal.coe_le_coe.mpr hq.2.le
    simpa [δ, Real.coe_toNNReal _ hp.le] using h
  exact (sInf_le (show (θ : Mass) ∈ (fun v : Time => (v : Mass)) ''
      {v : Time | (q : ℝ) ≤ Mechanism.psi T v} from ⟨θ,hrate,rfl⟩)).trans_lt
    (by rwa [hθM])
