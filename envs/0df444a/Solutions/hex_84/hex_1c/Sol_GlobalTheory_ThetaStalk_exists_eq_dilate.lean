-- Prove2me | solution 1 for GlobalTheory.ThetaStalk.exists_eq_dilate
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:24:20.99467+00:00
-- url     : https://prove2.me/submissions/ea244ba7-805a-4379-96b0-62d683deeb06

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_6f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceAnnihilatorRelativelyCompact
import Definitions.hex_7a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsAlt
import Definitions.hex_0b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionZeroOfInvariantFunctionals
import Theorems.hex_40.hex_a8.Thm_GlobalTheory_ThetaStalk_eq_one_of_pow_near
import Theorems.hex_ec.hex_86.Thm_GlobalTheory_ThetaStalk_eq_top_of_separates
import Theorems.hex_c5.hex_86.Thm_GlobalTheory_ThetaStalk_exists_nsmul_mem_open
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
noncomputable section
open GlobalTheory GlobalTheory.ThetaStalk
theorem solution {K : Type} [NormedField K] [IsUltrametricDist K] [ProperSpace K] (ψ : AddChar K ℂ)
    (hc : Continuous ψ) (hne : ∃ y, ψ y ≠ 1) (χ : AddChar K ℂ) {r : ℝ} (hr : 0 < r)
    (hχ : ∀ x, ‖x‖ < r → χ x = 1) : ∃ a, ∀ x, χ x = ψ (a * x) := by
  classical
  obtain ⟨δ, hδ, hψδ⟩ : ∃ δ > 0, ∀ x : K, ‖x‖ < δ → ψ x = 1 := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) (1 / 2) (by norm_num)
    refine ⟨δ, hδ, fun x hx => eq_one_of_pow_near fun n => ?_⟩
    have := h (x := n • x) (by
      rw [dist_zero_right]; exact (IsUltrametricDist.norm_nsmul_le x n).trans_lt hx)
    rwa [AddChar.map_zero_eq_one, dist_eq_norm, AddChar.map_nsmul_eq_pow] at this
  have hZ : IsClosed {y : K | ψ y ≠ 1} := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    refine fun y hy => ⟨δ, hδ, fun y' hy' => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hy ⊢
    rw [← add_sub_cancel y y', AddChar.map_add_eq_mul, hy, one_mul]
    exact hψδ _ (mem_ball_iff_norm.1 hy')
  obtain ⟨y₀, hy₀, hd⟩ := hZ.exists_infDist_eq_dist hne 0
  have hmin : ∀ y, ‖y‖ < ‖y₀‖ → ψ y = 1 := fun y hy => by
    by_contra h
    have := Metric.infDist_le_dist_of_mem (x := (0 : K)) (s := {y : K | ψ y ≠ 1}) h
    rw [hd, dist_zero_left, dist_zero_left] at this
    exact absurd hy (not_lt.2 this)
  have hy0 : 0 < ‖y₀‖ := norm_pos_iff.2 fun h => hy₀ (by rw [h, AddChar.map_zero_eq_one])
  let U : AddSubgroup K :=
    { carrier := Metric.ball 0 r
      add_mem' := fun {a b} ha hb => mem_ball_zero_iff.2
        ((IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt (mem_ball_zero_iff.1 ha) (mem_ball_zero_iff.1 hb)))
      zero_mem' := Metric.mem_ball_self hr
      neg_mem' := fun {a} ha => by simpa using ha }
  have hU : ∀ x, x ∈ U ↔ ‖x‖ < r := fun x => mem_ball_zero_iff
  have hlift : ∀ φ : AddChar K ℂ, (∀ x ∈ U, φ x = 1) → ∃ Λ : AddChar (K ⧸ U) ℂ, ∀ x : K, Λ x = φ x := by
    intro φ hφ
    refine ⟨⟨Quotient.lift φ fun a b hab => ?_, φ.map_zero_eq_one, ?_⟩, fun x => rfl⟩
    · have := hφ _ (QuotientAddGroup.leftRel_apply.1 hab)
      rw [← add_neg_cancel_left a b, AddChar.map_add_eq_mul, this, mul_one]
    · rintro ⟨a⟩ ⟨b⟩
      exact φ.map_add_eq_mul a b
  let B : Set K := {a | ∀ u ∈ U, ψ (a * u) = 1}
  have hB : IsCompact B := by
    refine (isCompact_closedBall (0 : K) (‖y₀‖ / r)).of_isClosed_subset ?_ fun a ha => ?_
    · simp only [B, Set.setOf_forall]
      exact isClosed_iInter fun u => isClosed_iInter fun _ =>
        isClosed_eq (hc.comp (continuous_id.mul continuous_const)) continuous_const
    · by_contra hn
      rw [mem_closedBall_zero_iff, not_le] at hn
      have hpos : 0 < ‖a‖ := lt_of_le_of_lt (by positivity) hn
      refine hy₀ ?_
      have := ha (y₀ / a) ((hU _).2 (by
        rw [norm_div, div_lt_iff₀ hpos]
        rw [div_lt_iff₀ hr] at hn
        linarith))
      rwa [mul_div_cancel₀ _ (norm_pos_iff.1 hpos)] at this
  obtain ⟨a, -, ha⟩ := hB.inter_iInter_nonempty (fun x : K => {a | χ x = ψ (a * x)})
    (fun x => isClosed_eq continuous_const (hc.comp (continuous_id.mul continuous_const))) fun s => by
    let P : AddSubgroup (K ⧸ U) := AddSubgroup.closure (s.image (QuotientAddGroup.mk : K → K ⧸ U) : Finset (K ⧸ U))
    have : Finite P := AddCommGroup.finite_of_fg_torsion P (by
      rintro ⟨⟨x⟩, hx⟩
      obtain ⟨N, hN, h⟩ := exists_nsmul_mem_open U Metric.isOpen_ball x
      exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, hN, Subtype.ext ((QuotientAddGroup.eq_zero_iff _).2 h)⟩)
    let H : AddSubgroup (AddChar P ℂ) :=
      { carrier := {Λ | ∃ a ∈ B, ∀ (x : K) (hx : (x : K ⧸ U) ∈ P), Λ ⟨x, hx⟩ = ψ (a * x)}
        add_mem' := by
          rintro Λ Λ' ⟨a, ha, h⟩ ⟨b, hb, h'⟩
          refine ⟨a + b, fun u hu => ?_, fun x hx => ?_⟩
          · rw [add_mul, AddChar.map_add_eq_mul, ha u hu, hb u hu, mul_one]
          · rw [add_mul, AddChar.map_add_eq_mul, AddChar.add_apply, h, h']
        zero_mem' := ⟨0, fun u _ => by simp, fun x _ => by simp⟩
        neg_mem' := by
          rintro Λ ⟨a, ha, h⟩
          refine ⟨-a, fun u hu => ?_, fun x hx => ?_⟩
          · rw [neg_mul, ← mul_neg]; exact ha _ (U.neg_mem hu)
          · rw [neg_mul, ← mul_neg, AddChar.neg_apply]
            exact h (-x) (P.neg_mem hx) }
    obtain ⟨Λ, hΛ⟩ := hlift χ fun x hx => hχ x ((hU x).1 hx)
    obtain ⟨a, ha, h⟩ := eq_top_of_separates H (by
      rintro ⟨⟨x⟩, hx⟩ hx0
      have hxr : r ≤ ‖x‖ := not_lt.1 fun h => hx0 (Subtype.ext ((QuotientAddGroup.eq_zero_iff _).2 ((hU x).2 h)))
      have hxp : 0 < ‖x‖ := hr.trans_le hxr
      have hb : y₀ / x ∈ B := fun u hu => hmin _ (by
        rw [norm_mul, norm_div, div_mul_eq_mul_div, div_lt_iff₀ hxp]
        exact mul_lt_mul_of_pos_left (((hU u).1 hu).trans_le hxr) hy0)
      obtain ⟨Λ', hΛ'⟩ := hlift (ψ.mulShift (y₀ / x)) hb
      refine ⟨Λ'.compAddMonoidHom P.subtype, ⟨_, hb, fun z _ => hΛ' z⟩, fun h => hy₀ ?_⟩
      have := (hΛ' x).symm.trans h
      rwa [AddChar.mulShift_apply, div_mul_cancel₀ _ (norm_pos_iff.1 hxp)] at this) (Λ.compAddMonoidHom P.subtype)
    refine ⟨a, ha, Set.mem_iInter₂.2 fun x hx => ?_⟩
    exact (hΛ x).symm.trans (h x (AddSubgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))))
  exact ⟨a, fun x => Set.mem_iInter.1 ha x⟩
