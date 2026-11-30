-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.unitApprox_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:03:08.634614+00:00
-- url     : https://prove2.me/submissions/e0308c7b-47b6-4017-a64f-9fc4b7c3d81c

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Theorems.hex_3c.hex_b8.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_geomInv_le
import Theorems.hex_3b.hex_4f.Thm_GroundTheory_PAdicHodge_Laurent_tNeg_add_tSmall_add_tBig
import Theorems.hex_5d.hex_67.Thm_GroundTheory_PAdicHodge_Laurent_tNeg_spec
import Theorems.hex_27.hex_36.Thm_GroundTheory_PAdicHodge_Laurent_tSmall_spec
import Theorems.hex_8a.hex_11.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_tBig_le
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_96.hex_1c.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_gaussNorm_sub_le
import Theorems.hex_e9.hex_0a.Thm_GroundTheory_PAdicHodge_Laurent_cmul_one_add_geomInv
import Theorems.hex_8f.hex_8d.Thm_GroundTheory_PAdicHodge_Laurent_cmul_rearrange
import Theorems.hex_63.hex_f1.Thm_GroundTheory_PAdicHodge_Laurent_cmul_single_zero_one
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_f8.hex_b6.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_sub_le
import Theorems.hex_aa.hex_69.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_trunc_le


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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {r s s' μ q' : ℝ} {n₀ : ℕ} {t : ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hr : 0 < r) (hrs' : r ≤ s') (hs's : s' ≤ s) (hs1 : s < 1)
    (hq' : 0 < q') (hbig : ∀ x : K, 1 < ‖x‖ → 1 ≤ q' * ‖x‖) (hn₀ : q' ≤ s ^ n₀)
    (hconv : ∀ ρ ∈ Set.Icc r s, ConvergesAt t ρ) (hμ : ∀ ρ ∈ Set.Icc r s, gaussNorm t ρ ≤ μ)
    (hμ1 : μ < 1) :
    ∃ G Gi t' : ℤ → K, (∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt G ρ ∧ ConvergesAt Gi ρ) ∧
      cmul G Gi = Pi.single 0 1 ∧
      (∀ ρ ∈ Set.Icc r s, ConvergesAt t' ρ ∧ gaussNorm t' ρ ≤ μ) ∧
      (∀ ρ ∈ Set.Icc r s', gaussNorm t' ρ ≤ max ((s' / s) ^ n₀) (gaussNorm t ρ ^ 2)) ∧
      Pi.single 0 1 + t = cmul G (Pi.single 0 1 + t') := by
  have hrs : r ≤ s := hrs'.trans hs's
  have hs0 : 0 < s := hr.trans_le hrs
  have hcr := hconv r ⟨le_rfl, hrs⟩
  have hμr := hμ r ⟨le_rfl, hrs⟩
  have hμ0 : 0 ≤ μ := (gaussNorm_nonneg hr).trans hμr
  set tn := tNeg t
  set ts := tSmall t
  set tb := tBig t
  have Ntn : ∀ ρ, r ≤ ρ → ConvergesAt tn ρ ∧ gaussNorm tn ρ ≤ μ := fun ρ h => tNeg_spec hr hcr hμr h
  have Nts : ∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt ts ρ ∧ gaussNorm ts ρ ≤ max μ ρ :=
    fun ρ h h1 => tSmall_spec hr hcr hμr h h1
  have d0 : ∀ ρ, ConvergesAt (Pi.single 0 (1 : K)) ρ := fun ρ => convergesAt_single 0 1 ρ

  have Cgn : ∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt (geomInv tn) ρ ∧ gaussNorm (geomInv tn) ρ ≤ 1 := by
    intro ρ h h1
    have hρ := hr.trans_le h
    have hq : gaussNorm tn ρ < 1 := (Ntn ρ h).2.trans_lt hμ1
    exact ⟨(Ntn ρ h).1.geomInv hρ hq, gaussNorm_geomInv_le hρ (Ntn ρ h).1 hq⟩
  have Cgs : ∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt (geomInv ts) ρ ∧ gaussNorm (geomInv ts) ρ ≤ 1 := by
    intro ρ h h1
    have hρ := hr.trans_le h
    have hq : gaussNorm ts ρ < 1 := (Nts ρ h h1).2.trans_lt (max_lt hμ1 h1)
    exact ⟨(Nts ρ h h1).1.geomInv hρ hq, gaussNorm_geomInv_le hρ (Nts ρ h h1).1 hq⟩
  set G := cmul (Pi.single 0 1 + tn) (Pi.single 0 1 + ts) with hG
  set Gi := cmul (geomInv tn) (geomInv ts) with hGi
  have hGc : ∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt G ρ ∧ ConvergesAt Gi ρ := by
    intro ρ h h1
    have hρ := hr.trans_le h
    exact ⟨((d0 ρ).add hρ (Ntn ρ h).1).cmul hρ ((d0 ρ).add hρ (Nts ρ h h1).1),
      (Cgn ρ h h1).1.cmul hρ (Cgs ρ h h1).1⟩
  have hr1 : r < 1 := hrs.trans_lt hs1
  have hGG : cmul G Gi = Pi.single 0 1 := by
    rw [hG, hGi, cmul_rearrange hr ((d0 r).add hr (Ntn r le_rfl).1)
      ((d0 r).add hr (Nts r le_rfl hr1).1) (Cgn r le_rfl hr1).1 (Cgs r le_rfl hr1).1,
      cmul_one_add_geomInv hr (Ntn r le_rfl).1 ((Ntn r le_rfl).2.trans_lt hμ1),
      cmul_one_add_geomInv hr (Nts r le_rfl hr1).1 ((Nts r le_rfl hr1).2.trans_lt
        (max_lt hμ1 hr1)), cmul_single_zero_one]
  set X := tb - cmul tn ts with hX
  set t' := cmul X Gi with ht'

  have CX : ∀ ρ ∈ Set.Icc r s, ConvergesAt X ρ := by
    intro ρ hρ
    have hρ0 := hr.trans_le hρ.1
    exact ((hconv ρ hρ).trunc hρ0 _).sub hρ0 ((Ntn ρ hρ.1).1.cmul hρ0 (Nts ρ hρ.1
      (hρ.2.trans_lt hs1)).1)
  have Ct' : ∀ ρ ∈ Set.Icc r s, ConvergesAt t' ρ := fun ρ hρ =>
    (CX ρ hρ).cmul (hr.trans_le hρ.1) (hGc ρ hρ.1 (hρ.2.trans_lt hs1)).2

  have bound : ∀ ρ ∈ Set.Icc r s, gaussNorm t' ρ ≤
      max (gaussNorm tb ρ) (gaussNorm tn ρ * gaussNorm ts ρ) := by
    intro ρ hρ
    have hρ0 := hr.trans_le hρ.1
    have hρ1 := hρ.2.trans_lt hs1
    have cb : ConvergesAt tb ρ := (hconv ρ hρ).trunc hρ0 _
    have cn := (Ntn ρ hρ.1).1
    have cs := (Nts ρ hρ.1 hρ1).1
    have hGi1 : gaussNorm Gi ρ ≤ 1 :=
      (gaussNorm_cmul_le hρ0 (Cgn ρ hρ.1 hρ1).1 (Cgs ρ hρ.1 hρ1).1).trans
        (mul_le_one₀ (Cgn ρ hρ.1 hρ1).2 (gaussNorm_nonneg hρ0) (Cgs ρ hρ.1 hρ1).2)
    calc gaussNorm t' ρ ≤ gaussNorm X ρ * gaussNorm Gi ρ :=
          gaussNorm_cmul_le hρ0 (CX ρ hρ) (hGc ρ hρ.1 hρ1).2
      _ ≤ gaussNorm X ρ * 1 :=
          mul_le_mul_of_nonneg_left hGi1 (gaussNorm_nonneg hρ0)
      _ = gaussNorm X ρ := mul_one _
      _ ≤ max (gaussNorm tb ρ) (gaussNorm (cmul tn ts) ρ) :=
          gaussNorm_sub_le hρ0 cb (cn.cmul hρ0 cs)
      _ ≤ _ := max_le_max le_rfl (gaussNorm_cmul_le hρ0 cn cs)
  refine ⟨G, Gi, t', hGc, hGG, fun ρ hρ => ⟨Ct' ρ hρ, ?_⟩, fun ρ hρ => ?_, ?_⟩
  · have hρ0 := hr.trans_le hρ.1
    have ht := hμ ρ hρ
    have e1 : gaussNorm tb ρ ≤ μ := (gaussNorm_trunc_le hρ0 (hconv ρ hρ) _).trans ht
    have e2 : gaussNorm tn ρ ≤ μ := (gaussNorm_trunc_le hρ0 (hconv ρ hρ) _).trans ht
    have e3 : gaussNorm ts ρ ≤ μ := (gaussNorm_trunc_le hρ0 (hconv ρ hρ) _).trans ht
    have e4 : gaussNorm tn ρ * gaussNorm ts ρ ≤ μ :=
      (mul_le_mul e2 e3 (gaussNorm_nonneg hρ0) hμ0).trans
        (by nlinarith)
    exact (bound ρ hρ).trans (max_le e1 e4)
  · have hρs : ρ ∈ Set.Icc r s := ⟨hρ.1, hρ.2.trans hs's⟩
    have hρ0 := hr.trans_le hρ.1
    have e1 : gaussNorm tb ρ ≤ (s' / s) ^ n₀ :=
      gaussNorm_tBig_le hq' hbig hs0 hs1 hs's hn₀ (hconv s ⟨hrs, le_rfl⟩) (hμ s ⟨hrs, le_rfl⟩)
        hμ1 hρ0 hρ.2
    have e2 : gaussNorm tn ρ ≤ gaussNorm t ρ := gaussNorm_trunc_le hρ0 (hconv ρ hρs) _
    have e3 : gaussNorm ts ρ ≤ gaussNorm t ρ := gaussNorm_trunc_le hρ0 (hconv ρ hρs) _
    have e4 : gaussNorm tn ρ * gaussNorm ts ρ ≤ gaussNorm t ρ ^ 2 := by
      rw [sq]; exact mul_le_mul e2 e3 (gaussNorm_nonneg hρ0) (gaussNorm_nonneg hρ0)
    exact (bound ρ hρs).trans (max_le_max e1 e4)
  ·
    haveI : Fact (∃ ρ ∈ Set.Icc r s, 0 < ρ) := ⟨⟨r, ⟨le_rfl, hrs⟩, hr⟩⟩
    let A := AnnulusRing K (Set.Icc r s)
    have hρ1 : ∀ ρ ∈ Set.Icc r s, ρ < 1 := fun ρ hρ => hρ.2.trans_lt hs1
    let eT : A := ⟨t, fun ρ hρ _ => hconv ρ hρ⟩
    let eTn : A := ⟨tn, fun ρ hρ _ => (Ntn ρ hρ.1).1⟩
    let eTs : A := ⟨ts, fun ρ hρ _ => (Nts ρ hρ.1 (hρ1 ρ hρ)).1⟩
    let eTb : A := ⟨tb, fun ρ hρ h0 => (hconv ρ hρ).trunc h0 _⟩
    let eGn : A := ⟨geomInv tn, fun ρ hρ _ => (Cgn ρ hρ.1 (hρ1 ρ hρ)).1⟩
    let eGs : A := ⟨geomInv ts, fun ρ hρ _ => (Cgs ρ hρ.1 (hρ1 ρ hρ)).1⟩
    have hsum : eTn + eTs + eTb = eT := AnnulusRing.ext (tNeg_add_tSmall_add_tBig t)
    have hGG' : (1 + eTn) * (1 + eTs) * (eGn * eGs) = 1 := AnnulusRing.ext hGG
    have key : 1 + eT = (1 + eTn) * (1 + eTs) * (1 + (eTb - eTn * eTs) * (eGn * eGs)) := by
      linear_combination -hsum - (eTb - eTn * eTs) * hGG'
    exact congrArg AnnulusRing.coeff key
end GroundTheory.PAdicHodge.Laurent
