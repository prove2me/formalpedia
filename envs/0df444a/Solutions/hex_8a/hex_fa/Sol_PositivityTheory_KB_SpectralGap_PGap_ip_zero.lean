-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.PGap.ip_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:32:29.206891+00:00
-- url     : https://prove2.me/submissions/d7de89d3-f1a6-4afa-9033-9ef088136af5

import Definitions.hex_24.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGapAvg
import Definitions.hex_1f.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_MeasurableLift
import Definitions.hex_d7.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AeEqCosetAvgOfMemInvariantSubspace
import Theorems.hex_c3.hex_51.Thm_PositivityTheory_KB_SpectralGap_PGap_u_inv
import Theorems.hex_1b.hex_5e.Thm_PositivityTheory_KB_SpectralGap_PGap_u_int_eq
import Theorems.hex_f6.hex_8c.Thm_PositivityTheory_KB_SpectralGap_PGap_int_eq_inv
import Theorems.hex_aa.hex_cf.Thm_PositivityTheory_KB_SpectralGap_PGap_integrableOn_mul
import Theorems.hex_3a.hex_fa.Thm_PositivityTheory_KB_SpectralGap_PGap_avg_mul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.PGap
variable {Λ S : Type} [Group Λ] [Countable Λ] [Group S] [MeasurableSpace S] [MeasurableMul S]
  {μ : Measure S} [μ.IsMulLeftInvariant] {j : Λ →* S}
  (hU : Unfold) (hj : Function.Injective j) {B : Subgroup Λ} {DB : Set S}
  (hDB : IsFundamentalDomain (B.map j) DB μ)
include hU hj hDB
namespace PositivityTheory.KB.SpectralGap.PGap
theorem _root_.solution {E : Subgroup Λ} (hBE : B ≤ E) (hi : (B.subgroupOf E).index ≠ 0) {DE : Set S}
    (hDE : IsFundamentalDomain (E.map j) DE μ) {a r : S → ℝ} (ha : Good j B μ DB a) (haE : LInv j E a)
    (hr : Good j B μ DB r) (hr' : Good j B μ DB (avg j B E r)) :
    ∫ x in DB, a x * (r x - avg j B E r x) ∂μ = 0 := by
  obtain ⟨ham, hainv, haL⟩ := ha
  obtain ⟨hrm, hrinv, hrL⟩ := hr
  obtain ⟨hsm, hsinv, hsL⟩ := hr'
  have haB : LInv j B a := fun γ hγ x => haE γ (hBE hγ) x
  have hint1 : IntegrableOn (fun x => a x * r x) DB μ := integrableOn_mul haL hrL
  have hint2 : IntegrableOn (fun x => a x * avg j B E r x) DB μ := integrableOn_mul haL hsL
  have hsE : LInv j E (avg j B E r) := u_inv μ hU hj hBE hi hrinv
  have harB : LInv j B (fun x => a x * r x) := by
    intro γ hγ x
    simp only [haB γ hγ x, hrinv γ hγ x]
  have haE2 : LInv j E (fun x => a x * avg j B E r x) := by
    intro γ hγ x
    simp only [haE γ hγ x, hsE γ hγ x]
  have e1 : ∫ x in DB, a x * r x ∂μ =
      (B.subgroupOf E).index * ∫ x in DE, avg j B E (fun y => a y * r y) x ∂μ :=
    u_int_eq μ hU hj hBE hi hDE hDB (ham.mul hrm) harB hint1
  have e2 : ∫ x in DB, a x * avg j B E r x ∂μ =
      (B.subgroupOf E).index * ∫ x in DE, a x * avg j B E r x ∂μ :=
    int_eq_inv μ hU hj hBE hi hDE hDB (ham.mul hsm) haE2 hint2
  simp only [avg_mul_left j haE r] at e1
  simp_rw [mul_sub]
  rw [integral_sub hint1 hint2, e1, e2, sub_self]
end PositivityTheory.KB.SpectralGap.PGap
