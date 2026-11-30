-- Prove2me | solution 1 for FairSelling.PotTPS.qsell_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:59:24.456211+00:00
-- url     : https://prove2.me/submissions/df4a2465-2114-40aa-bb22-9af9447ed1a7

import Mathlib
import Definitions.hex_a9.hex_40.Def_RequestProject_TPSSefxPotStep
import Definitions.hex_1b.hex_6b.Def_RequestProject_TPSSefxStep
import Definitions.hex_de.hex_c3.Def_RequestProject_TPSSefxPotImp
import Theorems.hex_73.hex_7c.Thm_FairSelling_CfgTPS_Qc_claimed
import Theorems.hex_41.hex_c2.Thm_FairSelling_CfgTPS_Qc_empty_le
import Theorems.hex_e2.hex_e4.Thm_FairSelling_CfgTPS_Qc_nonneg
import Theorems.hex_c7.hex_9d.Thm_FairSelling_ChargeTPS_CStage_toStage_bundle
import Theorems.hex_71.hex_30.Thm_FairSelling_ChargeTPS_CStage_toStage_cash
import Theorems.hex_f8.hex_8f.Thm_FairSelling_ChargeTPS_CStage_toStage_served
import Theorems.hex_d9.hex_34.Thm_FairSelling_ChargeTPS_req_eq_thr
import Theorems.hex_a7.hex_9d.Thm_FairSelling_ChargeTPS_req_nonneg
import Theorems.hex_b7.hex_57.Thm_FairSelling_PotTPS_QStage_pot_of_pool
import Theorems.hex_33.hex_8c.Thm_FairSelling_PotTPS_QStage_req_eq_thr
import Theorems.hex_c2.hex_be.Thm_FairSelling_PotTPS_QStage_req_nonneg
import Theorems.hex_61.hex_de.Thm_FairSelling_PotTPS_QStage_toStage_bundle
import Theorems.hex_f0.hex_2f.Thm_FairSelling_PotTPS_QStage_toStage_cash
import Theorems.hex_05.hex_59.Thm_FairSelling_PotTPS_QStage_toStage_served
import Theorems.hex_64.hex_d7.Thm_FairSelling_PotTPS_QStage_toStage_soldSet
import Theorems.hex_2a.hex_d7.Thm_FairSelling_PotTPS_qstep_assign
import Theorems.hex_d5.hex_ea.Thm_FairSelling_restrictVal_mem
attribute [local simp] FairSelling.ChargeTPS.CStage.toStage_bundle
attribute [local simp] FairSelling.ChargeTPS.CStage.toStage_cash
attribute [local simp] FairSelling.ChargeTPS.CStage.toStage_served
attribute [local simp] FairSelling.PotTPS.QStage.toStage_bundle
attribute [local simp] FairSelling.PotTPS.QStage.toStage_cash
attribute [local simp] FairSelling.PotTPS.QStage.toStage_served
attribute [local simp] FairSelling.PotTPS.QStage.toStage_soldSet
attribute [local simp] FairSelling.restrictVal_mem



set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.PotTPS
open ChargeTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
variable (v : Fin n → G → ℝ) (p : G → ℝ) (eps : ℝ)
namespace FairSelling.PotTPS
theorem _root_.solution (hn : 0 < n) (hp : ∀ g, 0 ≤ p g) (heps : 0 ≤ eps)
    {s : QStage G n} (hs : s.Good v p eps) (k0 : Fin n) {g0 : G} (hg0 : g0 ∈ s.pool)
    (hqle : CfgTPS.Qc v p (s.req v p eps) k0 (∅ : Finset G) ≤ p g0) :
    ∃ s' : QStage G n, s'.Good v p eps ∧
      (s.served.card < s'.served.card ∨
        (s.served.card = s'.served.card ∧ s.total v p + eps ≤ s'.total v p)) := by
  classical
  set q := CfgTPS.Qc v p (s.req v p eps) k0 (∅ : Finset G) with hqdef
  obtain ⟨k, hclaim⟩ := CfgTPS.Qc_claimed v p (s.req v p eps) k0 (∅ : Finset G)
  have hreq0 : ∀ m, 0 ≤ s.req v p eps m := fun m => QStage.req_nonneg hn hp heps hs m
  have hqreq : ∀ m, q ≤ s.req v p eps m := fun m =>
    CfgTPS.Qc_empty_le (w := v) (p := p) (k0 := k0) hreq0 m
  have hq0 : 0 ≤ q := CfgTPS.Qc_nonneg v p (s.req v p eps) k0 _
  have hclaim' : s.req v p eps k ≤ vbarSum (v k) p ∅ + q := by simpa [vbarSum] using hclaim
  refine qstep_assign v p eps hn hp heps hs (S := ∅) (S₀ := ∅) (Src := {g0}) (Snew := {g0})
    (by simp) (by simp) (by simp) hq0 le_rfl (by simp) (fun _ => ⟨rfl, rfl, rfl⟩)
    (Or.inr ⟨rfl, Finset.singleton_subset_iff.mpr hg0⟩) (by simp) ?_ ?_ (by simp)
    (by simpa using hq0) hclaim' (by simp) ?_ (by simp)
  · intro g hg
    rw [Finset.mem_singleton.mp hg, QStage.pot_of_pool hg0]
    exact hqle
  · intro _ j hj
    have h1 := hqreq j
    rwa [QStage.req_eq_thr hj] at h1
  · intro j _
    left
    simpa [vbarSum] using hqreq j
end FairSelling.PotTPS
