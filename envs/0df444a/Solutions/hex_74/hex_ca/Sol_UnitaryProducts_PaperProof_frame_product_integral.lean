-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frame_product_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:12:51.343092+00:00
-- url     : https://prove2.me/submissions/f33064c4-fac3-4f67-b015-660777f448f0

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Theorems.hex_c5.hex_d1.Thm_UnitaryProducts_PaperProof_frameIntegrand_regulated
public import Theorems.hex_db.hex_1c.Thm_UnitaryProducts_PaperProof_frameIntegral_regular
public import Theorems.hex_10.hex_6c.Thm_UnitaryProducts_PaperProof_frame_path_hasDerivAt
public import Theorems.hex_11.hex_f6.Thm_UnitaryProducts_PaperProof_frame_product_hasDerivAt
public import Theorems.hex_83.hex_0b.Thm_UnitaryProducts_Prose_regulated_mul
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
public import Theorems.hex_f0.hex_1a.Thm_UnitaryProducts_Regulated_intervalIntegrable_on
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_f4.hex_6b.Thm_UnitaryProducts_isHermitian_of_unitary_solution
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {a b : ℝ} (hab : a ≤ b) {K G U V : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b) :
    (∫ t in a..b, star (U t) * V t * frameIntegrand K G V t) +
      I • (∫ t in a..b, star (U t) * V t * frameIntegrand K G V t *
        frameIntegral K G V a t) = star (U b) * V b * frameIntegral K G V a b := by
  obtain ⟨hSc, hSa, ES, hES, hSd⟩ := frameIntegral_regular hab hKr hGr hV.1
  obtain ⟨EU, hEU, hUd⟩ := hU.2.2.2
  obtain ⟨EV, hEV, hVd⟩ := hV.2.2.2
  let Q := fun t ↦ star (U t) * V t
  let B := frameIntegrand K G V
  let S := frameIntegral K G V a
  have hQB : IsRegulated (fun t ↦ Q t * B t) a b := Prose.regulated_mul
    (Prose.regulated_of_continuousOn (hU.1.star.mul hV.1))
    (frameIntegrand_regulated hKr hGr hV.1)
  have hQBi := hQB.intervalIntegrable_on hab
  have hQBSi :=
    (Prose.regulated_mul hQB (Prose.regulated_of_continuousOn hSc)).intervalIntegrable_on hab
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t ↦ Q t * S t) (fun t ↦ Q t * B t + I • (Q t * B t * S t))
    hab ((hEU.union hEV).union hES) ((hU.1.star.mul hV.1).mul hSc) (fun t ht ↦ by
      have hu := (hUd t (Ioo_subset_Icc_self ht.1)
        (fun h ↦ ht.2 (Or.inl (Or.inl h)))).hasDerivAt (Icc_mem_nhds ht.1.1 ht.1.2)
      have hv := (hVd t (Ioo_subset_Icc_self ht.1)
        (fun h ↦ ht.2 (Or.inl (Or.inr h)))).hasDerivAt (Icc_mem_nhds ht.1.1 ht.1.2)
      have hk := isHermitian_of_unitary_solution hu
        (Filter.eventually_of_mem (Icc_mem_nhds ht.1.1 ht.1.2) hU.2.2.1)
      have hVV := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr
        (hV.2.2.1 t (Ioo_subset_Icc_self ht.1)))
      exact frame_product_hasDerivAt (frame_path_hasDerivAt hk hu hv hVV)
        (hSd t ht.1 (fun h ↦ ht.2 (Or.inr h))))
    (hQBi.add (hQBSi.smul I))
  have hISi : IntervalIntegrable (fun t ↦ I • (Q t * B t * S t)) volume a b :=
    hQBSi.smul I
  rw [intervalIntegral.integral_add hQBi hISi,
    intervalIntegral.integral_smul] at hFTC
  simpa only [Q, B, S, hSa, mul_zero, sub_zero] using hFTC
end UnitaryProducts.PaperProof
