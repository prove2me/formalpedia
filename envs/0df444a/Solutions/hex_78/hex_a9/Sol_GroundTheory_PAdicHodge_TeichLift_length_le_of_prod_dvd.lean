-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.length_le_of_prod_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:16:17.467938+00:00
-- url     : https://prove2.me/submissions/c8afab8f-e847-438b-8a7b-48e786a83a71

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Theorems.hex_7a.hex_82.Thm_GroundTheory_PAdicHodge_TeichLift_annLogNorm_of_mem
import Theorems.hex_2d.hex_5c.Thm_GroundTheory_PAdicHodge_TeichLift_convexOn_annLogNorm
import Theorems.hex_c6.hex_ec.Thm_GroundTheory_PAdicHodge_TeichLift_slope_le_slope_of_convexOn
import Theorems.hex_f4.hex_04.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_annNorm_list_prod__Ann_fee80aa6ab40
import Theorems.hex_5b.hex_21.Thm_GroundTheory_PAdicHodge_TeichLift_list_prod_max_eq_left
import Theorems.hex_e7.hex_39.Thm_GroundTheory_PAdicHodge_TeichLift_list_prod_max_eq_right
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_c2.hex_5b.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_mul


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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (w : T.Ann ρ0 σ0) (hw : ∀ r, 0 < T.annNorm ρ0 σ0 r w)
    (a b c d : AnnRad ρ0 σ0) (hab : (a : ℝ) < b) (hbc : (b : ℝ) ≤ c) (hcd : (c : ℝ) < d)
    (l : List T.Pt) (hl : ∀ P ∈ l, (b : ℝ) ≤ T.ptRad P.1 ∧ T.ptRad P.1 ≤ c)
    (hdvd : (l.map fun P => T.ξAnn P.1).prod ∣ w) :
    (l.length : ℝ) ≤
      (Real.log (T.annNorm ρ0 σ0 d w) - Real.log (T.annNorm ρ0 σ0 c w)) / (Real.log d - Real.log c) -
      (Real.log (T.annNorm ρ0 σ0 b w) - Real.log (T.annNorm ρ0 σ0 a w)) / (Real.log b - Real.log a) := by
  obtain ⟨q, hq⟩ := hdvd
  set P := (l.map fun P => T.ξAnn P.1).prod
  have hpos : ∀ r : AnnRad ρ0 σ0, 0 < T.annNorm ρ0 σ0 r P := fun r => by
    rw [T.annNorm_list_prod_ξAnn]
    exact List.prod_pos fun x hx => by
      obtain ⟨Q, -, rfl⟩ := List.mem_map.1 hx
      exact lt_of_lt_of_le (T.ptRad_pos' Q.2) (le_max_left _ _)
  have hqpos : ∀ r, 0 < T.annNorm ρ0 σ0 r q := fun r => by
    have h := hw r
    rw [hq, annNorm_mul] at h
    exact pos_of_mul_pos_right h (hpos r).le
  have hnw : ∀ r : AnnRad ρ0 σ0, Real.log (T.annNorm ρ0 σ0 r w) =
      Real.log (T.annNorm ρ0 σ0 r P) + Real.log (T.annNorm ρ0 σ0 r q) := fun r => by
    rw [hq, annNorm_mul, Real.log_mul (hpos r).ne' (hqpos r).ne']
  have hPa : T.annNorm ρ0 σ0 a P = (l.map fun P => T.ptRad P.1).prod := by
    rw [T.annNorm_list_prod_ξAnn, T.list_prod_max_eq_left l fun Q hQ => hab.le.trans (hl Q hQ).1]
  have hPb : T.annNorm ρ0 σ0 b P = (l.map fun P => T.ptRad P.1).prod := by
    rw [T.annNorm_list_prod_ξAnn, T.list_prod_max_eq_left l fun Q hQ => (hl Q hQ).1]
  have hPc : T.annNorm ρ0 σ0 c P = (c : ℝ) ^ l.length := by
    rw [T.annNorm_list_prod_ξAnn, T.list_prod_max_eq_right l fun Q hQ => (hl Q hQ).2]
  have hPd : T.annNorm ρ0 σ0 d P = (d : ℝ) ^ l.length := by
    rw [T.annNorm_list_prod_ξAnn, T.list_prod_max_eq_right l fun Q hQ => (hl Q hQ).2.trans hcd.le]
  have hmem : ∀ r : AnnRad ρ0 σ0, Real.log r ∈ Set.Icc (Real.log σ0) (Real.log ρ0) := fun r =>
    ⟨Real.log_le_log σ0.2.1 r.2.1, Real.log_le_log (σ0.2.1.trans_le r.2.1) r.2.2⟩
  have hc0 : (0 : ℝ) < c := σ0.2.1.trans_le c.2.1
  have hd0 : (0 : ℝ) < d := σ0.2.1.trans_le d.2.1
  have ha0 : (0 : ℝ) < a := σ0.2.1.trans_le a.2.1
  have hb0 : (0 : ℝ) < b := σ0.2.1.trans_le b.2.1
  have hlab : Real.log a < Real.log b := Real.log_lt_log ha0 hab
  have hlbc : Real.log b ≤ Real.log c := Real.log_le_log hb0 hbc
  have hlcd : Real.log c < Real.log d := Real.log_lt_log hc0 hcd
  have key := slope_le_slope_of_convexOn (T.convexOn_annLogNorm q hqpos) (hmem a) (hmem b) (hmem c)
    (hmem d) hlab hlbc hlcd
  rw [T.annLogNorm_of_mem, T.annLogNorm_of_mem, T.annLogNorm_of_mem, T.annLogNorm_of_mem] at key
  rw [hnw a, hnw b, hnw c, hnw d, hPa, hPb, hPc, hPd, Real.log_pow, Real.log_pow]
  have e1 : (Real.log (l.map fun P => T.ptRad P.1).prod + Real.log (T.annNorm ρ0 σ0 b q) -
      (Real.log (l.map fun P => T.ptRad P.1).prod + Real.log (T.annNorm ρ0 σ0 a q))) /
      (Real.log b - Real.log a) =
      (Real.log (T.annNorm ρ0 σ0 b q) - Real.log (T.annNorm ρ0 σ0 a q)) / (Real.log b - Real.log a) := by
    congr 1; ring
  have e2 : ((l.length : ℝ) * Real.log d + Real.log (T.annNorm ρ0 σ0 d q) -
      ((l.length : ℝ) * Real.log c + Real.log (T.annNorm ρ0 σ0 c q))) / (Real.log d - Real.log c) =
      l.length + (Real.log (T.annNorm ρ0 σ0 d q) - Real.log (T.annNorm ρ0 σ0 c q)) /
        (Real.log d - Real.log c) := by
    have hne : Real.log d - Real.log c ≠ 0 := by linarith
    field_simp
    ring
  rw [e1, e2]
  linarith
end GroundTheory.PAdicHodge.TeichLift
