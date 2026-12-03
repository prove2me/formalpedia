-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.divisor_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:29:42.387806+00:00
-- url     : https://prove2.me/submissions/d3d3bf9b-43ba-46e6-ae48-add4f5335816

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
import Definitions.hex_be.hex_44.Def_GroundTheory_PAdicHodge_RobbaDivisor
import Theorems.hex_db.hex_83.Thm_GroundTheory_PAdicHodge_Laurent_isUnitOn_of_cmul_eq_one
import Theorems.hex_af.hex_d4.Thm_GroundTheory_PAdicHodge_Laurent_IsUnitOn_inv
import Theorems.hex_4f.hex_c4.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_eq_one_of_sub_lt_one
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_54.hex_93.Thm_GroundTheory_PAdicHodge_Laurent_cmul_zero
import Theorems.hex_c7.hex_b9.Thm_GroundTheory_PAdicHodge_Laurent_exists_unit_approx
import Theorems.hex_4b.hex_75.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_cmul
import Theorems.hex_ff.hex_2a.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_neg
import Theorems.hex_58.hex_14.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_single_zero_one
import Theorems.hex_6a.hex_9d.Thm_GroundTheory_PAdicHodge_Laurent_zero_cmul
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {r s : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {t₀ t₁ q' δ : ℝ} {n₀ : ℕ} (hr : 0 < r) (h0 : r ≤ t₀) (h01 : t₀ ≤ t₁)
    (h1 : t₁ < 1) (hq' : 0 < q') (hbig : ∀ x : K, 1 < ‖x‖ → 1 ≤ q' * ‖x‖)
    (hn₀ : q' ≤ t₁ ^ n₀) (hδ : 0 < δ) (hB : max ((t₀ / t₁) ^ n₀) δ < 1)
    {d d' v D w : ℤ → K} (hd : ∀ ρ, 0 < ρ → ConvergesAt d ρ)
    (hd' : ∀ ρ, 0 < ρ → ConvergesAt d' ρ) (hv : IsUnitOn v r t₁) (hvd : Laurent.cmul d v = d')
    (hD : ∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt D ρ) (hw : IsUnitOn w r t₁)
    (hDw : D = Laurent.cmul d w) :
    ∃ D' w' z : ℤ → K, (∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt D' ρ) ∧
      (∀ s, r ≤ s → s < 1 → IsUnitOn w' r s) ∧ D' = Laurent.cmul d' w' ∧
      IsUnitOn z r t₁ ∧ D' = Laurent.cmul D z ∧
      ∀ ρ ∈ Set.Icc r t₀, gaussNorm (z - Pi.single 0 1) ρ ≤ max ((t₀ / t₁) ^ n₀) δ := by
  have hrt : r ≤ t₁ := h0.trans h01
  obtain ⟨hvi, hvvi⟩ := hv.inv hr hrt
  set vi := invDom v (lowIndex v r)
  set y := Laurent.cmul w vi with hydef
  have hy : IsUnitOn y r t₁ := hw.cmul hr hrt hvi
  obtain ⟨W, V, hWV, hWV1, happrox⟩ :=
    exists_unit_approx hr h0 h01 h1 hq' hbig hn₀ hy.1 hy.2.1 hy.2.2 hδ
  obtain ⟨hyi, hyyi⟩ := hy.inv hr hrt
  set yi := invDom y (lowIndex y r)
  have hWunit : ∀ s, r ≤ s → s < 1 → IsUnitOn W r s ∧ IsUnitOn V r s := fun s hs hs1 =>
    isUnitOn_of_cmul_eq_one hr hs (fun ρ hρ => (hWV ρ hρ.1 (hρ.2.trans_lt hs1)).1)
      (fun ρ hρ => (hWV ρ hρ.1 (hρ.2.trans_lt hs1)).2) hWV1
  have hWt := hWunit t₁ hrt h1
  refine ⟨Laurent.cmul d' W, W, Laurent.cmul yi W, fun ρ h1' h2' =>
    (hd' ρ (hr.trans_le h1')).cmul (hr.trans_le h1') (hWV ρ h1' h2').1,
    fun s hs hs1 => (hWunit s hs hs1).1, rfl, hyi.cmul hr hrt hWt.1, ?_, ?_⟩
  all_goals haveI : Fact (∃ ρ ∈ Set.Icc r t₁, 0 < ρ) := ⟨⟨r, ⟨le_rfl, hrt⟩, hr⟩⟩
  all_goals
    let I := Set.Icc r t₁
    let ed : AnnulusRing K I := ⟨d, fun ρ _ h => hd ρ h⟩
    let ed' : AnnulusRing K I := ⟨d', fun ρ _ h => hd' ρ h⟩
    let ev : AnnulusRing K I := ⟨v, fun ρ hρ _ => hv.1 ρ hρ⟩
    let evi : AnnulusRing K I := ⟨vi, fun ρ hρ _ => hvi.1 ρ hρ⟩
    let ew : AnnulusRing K I := ⟨w, fun ρ hρ _ => hw.1 ρ hρ⟩
    let eyi : AnnulusRing K I := ⟨yi, fun ρ hρ _ => hyi.1 ρ hρ⟩
    let eW : AnnulusRing K I := ⟨W, fun ρ hρ _ => hWt.1.1 ρ hρ⟩
    let eV : AnnulusRing K I := ⟨V, fun ρ hρ _ => hWt.2.1 ρ hρ⟩
    have k1 : ev * evi = 1 := AnnulusRing.ext hvvi
    have k2 : (ew * evi) * eyi = 1 := AnnulusRing.ext hyyi
    have k3 : eW * eV = 1 := AnnulusRing.ext hWV1
    have k4 : ed * ev = ed' := AnnulusRing.ext hvd
  ·
    have : ed' * eW = (ed * ew) * (eyi * eW) := by
      linear_combination (ed * eW * ew * eyi) * k1 - (ed * eW * ev) * k2 - eW * k4
    rw [hDw]
    exact congrArg AnnulusRing.coeff this
  · intro ρ hρ
    have hρ0 : 0 < ρ := hr.trans_le hρ.1
    have hρ1 : ρ ∈ Set.Icc r t₁ := ⟨hρ.1, hρ.2.trans h01⟩
    have hB' := happrox ρ hρ
    have hyV : ConvergesAt (Laurent.cmul y V) ρ := (hy.1 ρ hρ1).cmul hρ0 (hWt.2.1 ρ hρ1)
    have hz : ConvergesAt (Laurent.cmul yi W) ρ := (hyi.1 ρ hρ1).cmul hρ0 (hWt.1.1 ρ hρ1)
    have he : ConvergesAt (Laurent.cmul y V - Pi.single 0 1) ρ :=
      hyV.sub hρ0 (convergesAt_single 0 1 ρ)
    have hyV1 : gaussNorm (Laurent.cmul y V) ρ = 1 :=
      gaussNorm_eq_one_of_sub_lt_one hρ0 hyV (hB'.trans_lt hB)

    have r1 : (eyi * eW) * ((ew * evi) * eV) = 1 := by
      linear_combination (eW * eV) * k2 + k3
    have r2 : (eyi * eW) - 1 = -((eyi * eW) * ((ew * evi) * eV - 1)) := by
      linear_combination r1
    have c1 : Laurent.cmul (Laurent.cmul yi W) (Laurent.cmul y V) = Pi.single 0 1 :=
      congrArg AnnulusRing.coeff r1
    have c2 : Laurent.cmul yi W - Pi.single 0 1 =
        -Laurent.cmul (Laurent.cmul yi W) (Laurent.cmul y V - Pi.single 0 1) :=
      congrArg AnnulusRing.coeff r2
    have hne : (Pi.single 0 (1 : K) : ℤ → K) ≠ 0 := fun h0 => by simpa using congrFun h0 0
    have hz0 : Laurent.cmul yi W ≠ 0 := fun h0 => hne (by rw [← c1, h0, zero_cmul])
    have hyV0 : Laurent.cmul y V ≠ 0 := fun h0 => hne (by rw [← c1, h0, cmul_zero])
    have hz1 : gaussNorm (Laurent.cmul yi W) ρ = 1 := by
      have := gaussNorm_cmul hρ0 hz hyV hz0 hyV0
      rw [c1, gaussNorm_single_zero_one hρ0, hyV1, mul_one] at this
      exact this.symm
    rw [c2, gaussNorm_neg]
    calc gaussNorm (Laurent.cmul (Laurent.cmul yi W) (Laurent.cmul y V - Pi.single 0 1)) ρ
        ≤ gaussNorm (Laurent.cmul yi W) ρ * gaussNorm (Laurent.cmul y V - Pi.single 0 1) ρ :=
          gaussNorm_cmul_le hρ0 hz he
      _ ≤ _ := by rw [hz1, one_mul]; exact hB'
end GroundTheory.PAdicHodge.Laurent
