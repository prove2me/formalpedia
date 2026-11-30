-- Prove2me | solution 1 for ReciprocityTheory.AnForm.A.integral_gReg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:29:51.088083+00:00
-- url     : https://prove2.me/submissions/7be7b3fb-a931-4499-b2a5-2a340de2b1fa

import Definitions.hex_2d.hex_cb.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ContDiffOfContDiffOnZeroOff
import Definitions.hex_b1.hex_c4.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LogInt
import Definitions.hex_ac.hex_84.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_GreenCoord
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_31.hex_2a.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_HasCompactSupportCompHypInclAt
import Theorems.hex_3e.hex_65.Thm_ReciprocityTheory_AnForm_A_gReg_contDiff
import Theorems.hex_7f.hex_62.Thm_ReciprocityTheory_AnForm_A_hDens_props
import Theorems.hex_a2.hex_1d.Thm_ReciprocityTheory_AnForm_A_maDens_cons_eq_zero
import Theorems.hex_85.hex_ac.Thm_ReciprocityTheory_AnForm_A_maDens_cons_gReg
import Theorems.hex_c8.hex_5a.Thm_ReciprocityTheory_AnForm_A_minorDens_psiRef
import Theorems.hex_76.hex_e1.Thm_ReciprocityTheory_AnForm_A_parts_thm
import Theorems.hex_03.hex_3c.Thm_ReciprocityTheory_AnForm_A_psiRef_contDiff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace ReciprocityTheory.AnForm.A
theorem _root_.solution (i : Fin (n + 1)) {U : Set (Fin (n + 1) → ℂ)}
    {v : (Fin (n + 1) → ℂ) → ℝ} {φ : Fin n → (Fin (n + 1) → ℂ) → ℝ} (hp : PoincareLelongData U v φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ z, gReg ε (z i) * densV v φ z =
      ∫ z, gReg ε (z i) * maDens (Fin.cons (hDens i v φ) (psiRef n)) z := by
  obtain ⟨hh, hhc⟩ := hDens_props i hp
  obtain ⟨hU, hv, hvc, hvU, hφ⟩ := hp
  have hg : ContDiff ℝ 3 (fun y : Fin (n + 1) → ℂ => gReg ε (y i)) :=
    (gReg_contDiff hε).comp (contDiff_apply ℝ ℂ i)
  have h1 := (parts_thm n φ v (fun y => gReg ε (y i)) U
    ⟨hU, hv.contDiffOn, hvc, hvU, hg.contDiffOn,
      fun k => by exact_mod_cast contDiffOn_infty.1 (hφ k) 3⟩).2.2.2.2
  have h2 := (parts_thm n (psiRef n) (hDens i v φ) (fun y => gReg ε (y i)) Set.univ
    ⟨isOpen_univ, hh.contDiffOn, hhc, Set.subset_univ _, hg.contDiffOn,
      fun k => (psiRef_contDiff k).contDiffOn⟩).2.2.2.2
  simp only [maInt, Measure.restrict_univ] at h1 h2
  have e1 : ∫ z in U, gReg ε (z i) * maDens (Fin.cons v φ) z =
      ∫ z, gReg ε (z i) * maDens (Fin.cons v φ) z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [maDens_cons_eq_zero φ (fun h => hz (hvU h)), mul_zero]
  have e2 : ∫ z in U, v z * maDens (Fin.cons (fun y => gReg ε (y i)) φ) z =
      ∫ z, v z * maDens (Fin.cons (fun y => gReg ε (y i)) φ) z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hvU h)), zero_mul]
  rw [e1, e2] at h1
  unfold densV
  rw [h1, h2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [maDens_cons_gReg hε, minorDens_psiRef, hDens]
  ring
end ReciprocityTheory.AnForm.A
