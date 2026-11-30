-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_le_of_minimal_prime_over_coord_43e858181642
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:19:15.467148+00:00
-- url     : https://prove2.me/submissions/a592d249-3732-459f-97b6-998b5bc27118

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_53.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointSurj
import Theorems.hex_32.hex_59.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_sub_mem_mCoordIdeal_4d2948056be8
import Theorems.hex_1b.hex_be.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_mem_formSet_of_5f76653d30a9
import Theorems.hex_60.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_mem_formIdeal_80a902cf386a
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_98.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_congr_710959e0169d
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointSurjective
variable {T : Type} [Fintype T]
variable {K' : Type} [Field K']
namespace GroundTheory.Heights₂.Heights.VerticalPointSurjective
theorem _root_.solution (y : (Σ _ : Unit, T) → K') (t : T) (ht : y ⟨(), t⟩ ≠ 0)
    (hfin : Module.Finite ℤ (curveRing y)) (m : Ideal (curveRing y)) (hm : m.IsMaximal)
    (W Q : Ideal (MRing (fun _ : Unit => T))) (hQ : Q.IsPrime) (hPQ : mCoordIdeal y ≤ Q) (hQW : Q ≤ W)
    (hXt : (X ⟨(), t⟩ : MRing (fun _ : Unit => T)) ∉ W)
    (hWB : ∀ {g : MRing (fun _ : Unit => T)} {d : ℕ} (c : curveRing y),
      IsMultiHomog g (fun _ => d) → aeval y g = (c : K') * y ⟨(), t⟩ ^ d → (g ∈ W ↔ c ∈ m))
    (hWfrac : ∀ {f : MRing (fun _ : Unit => T)} {n : ℕ}, IsMultiHomog f (fun _ => n) →
      f ∈ W → ∃ a' b' : curveRing y, a' ∈ m ∧ b' ∉ m ∧
        ((b' : curveRing y) : K') * aeval y f = (a' : K') * y ⟨(), t⟩ ^ n)
    (hWforms : IsMultiHomogIdeal W) {a b : curveRing y} (ha0 : a ≠ 0)
    {s : MRing (fun _ : Unit => T)} (hs : IsMultiHomog s (fun _ => 1)) (hsQ : s ∈ Q)
    (hbx : (b : K') * aeval y s = (a : K') * y ⟨(), t⟩) : W ≤ Q := by
  have hXtpowQ : ∀ n, (X ⟨(), t⟩ : MRing (fun _ : Unit => T)) ^ n ∉ Q :=
    fun n h => hXt (hQW (hQ.mem_of_pow_mem _ h))
  have htr : ∀ {f g : MRing (fun _ : Unit => T)} {n : ℕ}, IsMultiHomog f (fun _ => n) →
      IsMultiHomog g (fun _ => n) → aeval y f = aeval y g → g ∈ Q → f ∈ Q := by
    intro f g n hf hg he hgQ
    have h1 := Q.add_mem (hPQ (sub_mem_mCoordIdeal y hf hg he)) hgQ
    rwa [sub_add_cancel] at h1
  have hIQm : formIdeal y t ht Q ≤ m := by
    intro c hc
    obtain ⟨e, g, hg, hv, hgQ⟩ := mem_formIdeal.mp hc
    exact (hWB c hg hv).mp (hQW hgQ)
  have haIQ : a ∈ formIdeal y t ht Q := by
    obtain ⟨e, h, hh, hv⟩ := exists_form y t ht b
    refine mem_formIdeal.mpr (mem_formSet_of (e + 1) (homogMul hh hs) ?_ (Q.mul_mem_left _ hsQ))
    rw [map_mul, hv]
    linear_combination (y ⟨(), t⟩ ^ e) * hbx
  have hIQprime : (formIdeal y t ht Q).IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one]
      intro h1
      obtain ⟨e, g, hg, hv, hgQ⟩ := mem_formIdeal.mp h1
      refine hXtpowQ e (htr (homogXtPow t e) hg ?_ hgQ)
      rw [map_pow, aeval_X, hv]
      simp
    · intro c1 c2 h12
      obtain ⟨e, g, hg, hv, hgQ⟩ := mem_formIdeal.mp h12
      obtain ⟨e1, h1, hh1, hv1⟩ := exists_form y t ht c1
      obtain ⟨e2, h2, hh2, hv2⟩ := exists_form y t ht c2
      have hf : h1 * h2 * X ⟨(), t⟩ ^ e ∈ Q := by
        refine htr (homogMul (homogMul hh1 hh2) (homogXtPow t e))
          (homogDeg (homogMul hg (homogXtPow t (e1 + e2))) (by omega)) ?_ (Q.mul_mem_right _ hgQ)
        simp only [map_mul, map_pow, aeval_X, hv1, hv2, hv]
        push_cast
        ring
      rcases hQ.mem_or_mem hf with h12 | h3
      · rcases hQ.mem_or_mem h12 with h1Q | h2Q
        · exact Or.inl (mem_formIdeal.mpr (mem_formSet_of e1 hh1 hv1 h1Q))
        · exact Or.inr (mem_formIdeal.mpr (mem_formSet_of e2 hh2 hv2 h2Q))
      · exact absurd h3 (hXtpowQ e)
  have hIQmax : (formIdeal y t ht Q).IsMaximal := by
    have hcomap : (formIdeal y t ht Q).comap (algebraMap ℤ (curveRing y)) ≠ ⊥ :=
      Ideal.comap_ne_bot_of_integral_mem ha0 haIQ (Algebra.IsIntegral.isIntegral a)
    have : ((formIdeal y t ht Q).comap (algebraMap ℤ (curveRing y))).IsPrime := Ideal.IsPrime.comap _
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ (IsPrime.to_maximal_ideal hcomap)
  have hIQeq : formIdeal y t ht Q = m := hIQmax.eq_of_le hm.ne_top hIQm

  obtain ⟨S, hS, hWS⟩ := hWforms
  intro f hfW
  rw [hWS] at hfW
  refine (Ideal.span_le.mpr ?_) hfW
  intro f hf
  obtain ⟨δ, hδ⟩ := hS f hf
  have hf' : IsMultiHomog f (fun _ => δ ()) :=
    HilbertSamuel.SectionBounded.homog_congr hδ fun k => by cases k; rfl
  have hfW' : f ∈ W := by rw [hWS]; exact Ideal.subset_span hf
  obtain ⟨a', b', ha'm, hb'm, hv'⟩ := hWfrac hf' hfW'
  have ha'IQ : a' ∈ formIdeal y t ht Q := by rw [hIQeq]; exact ha'm
  obtain ⟨ea, ga, hga, hva, hgaQ⟩ := mem_formIdeal.mp ha'IQ
  obtain ⟨eb, hb, hhb, hvb⟩ := exists_form y t ht b'
  have hbQ : hb ∉ Q := by
    intro h
    have hbIQ : b' ∈ formIdeal y t ht Q := mem_formIdeal.mpr (mem_formSet_of eb hhb hvb h)
    rw [hIQeq] at hbIQ
    exact hb'm hbIQ
  have h1 : hb * f * X ⟨(), t⟩ ^ ea ∈ Q := by
    refine htr (homogMul (homogMul hhb hf') (homogXtPow t ea))
      (homogDeg (homogMul hga (homogXtPow t (eb + δ ()))) (by omega)) ?_ (Q.mul_mem_right _ hgaQ)
    simp only [map_mul, map_pow, aeval_X, hvb, hva]
    linear_combination (y ⟨(), t⟩ ^ (eb + ea)) * hv'
  rcases hQ.mem_or_mem h1 with h2 | h3
  · rcases hQ.mem_or_mem h2 with h4 | h5
    · exact absurd h4 hbQ
    · exact h5
  · exact absurd h3 (hXtpowQ ea)
end GroundTheory.Heights₂.Heights.VerticalPointSurjective
