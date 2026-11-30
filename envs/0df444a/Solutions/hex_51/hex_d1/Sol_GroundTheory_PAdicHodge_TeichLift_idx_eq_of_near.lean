-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.idx_eq_of_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:34.047048+00:00
-- url     : https://prove2.me/submissions/728bfeff-cf87-4874-a87d-269f64ab67f5

import Mathlib
import Definitions.hex_d7.hex_e6.Def_GroundTheory_PAdicHodge_ExtRobbaRootPoly
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Polynomial
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {y y' : T.RobbaExt ρ0} (hy : y ≠ 0) {ρ : ℝ} (h : 0 < ρ ∧ ρ < ρ0) {η : ℝ}
    (hη : 0 < η) (hηle : ρ + η ≤ ρ0)
    (hlt : ∀ σ : Set.Ioc (0 : ℝ) ρ0, ρ ≤ σ → (σ : ℝ) ≤ ρ + η →
      T.extNorm ρ0 σ (y - y') < T.extNorm ρ0 σ y) :
    T.lowIdx y ρ = T.lowIdx y' ρ ∧ T.highIdx y ρ = T.highIdx y' ρ := by
  set a : Set.Ioc (0 : ℝ) ρ0 := ⟨ρ, h.1, h.2.le⟩
  set b : Set.Ioc (0 : ℝ) ρ0 := ⟨ρ + η, by linarith [h.1], hηle⟩
  have hy' : y' ≠ 0 := by
    rintro rfl
    have := hlt a le_rfl (by show ρ ≤ ρ + η; linarith)
    rw [sub_zero] at this
    exact lt_irrefl _ this
  obtain ⟨c, hc⟩ := T.exists_approx_norm hy' a b (by show ρ ≤ ρ + η; linarith)
  have h1 := T.idx_eq_of_approx hy' h hη hηle hc
  have h2 := T.idx_eq_of_approx hy h hη hηle (c := c) fun σ hσ1 hσ2 => by
    have e1 := hlt σ hσ1 hσ2
    have e2 := hc σ hσ1 hσ2
    have e3 : T.extNorm ρ0 σ y' = T.extNorm ρ0 σ y := by
      have := T.extNorm_eq_of_lt (x := y) (c := y') e1
      exact this
    have := T.extNorm_add_le σ (y - y') (y' - c)
    rw [sub_add_sub_cancel] at this
    exact this.trans_lt (max_lt e1 (e3 ▸ e2))
  exact ⟨h2.1.trans h1.1.symm, h2.2.trans h1.2.symm⟩
end GroundTheory.PAdicHodge.TeichLift
