-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_val_eq_of_isRep_f97263fd6052
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:17:33.860168+00:00
-- url     : https://prove2.me/submissions/2d9c1726-671c-4444-adf8-9d80d8a3aab3

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Theorems.hex_2a.hex_73.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_map_int_d73e59de5497
import Theorems.hex_9a.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_aeval_eq_zero_of_mem_be64c4e24d3f
import Theorems.hex_a2.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_cellMon_aeval_ne_c1a4f34e8039
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_04.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_aeval_cmon_3b7d97b0e271
import Theorems.hex_2f.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_smul_mk_f8b5b4651af7
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
theorem _root_.solution {I : ∀ k, Finset (ι k)} (hI : ∀ k, ∀ i ∈ I k, y ⟨k, i⟩ ≠ 0)
    {x : LocalizedModule (KH.cellMon ℤ I) (MRing ι ⧸ idealOver y ℤ)} {c c' : ∀ k, ι k} {s s' : Ω} {a : K → ℤ}
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (hc' : ∀ k, y ⟨k, c' k⟩ ≠ 0)
    (hx : IsRep y ℤ (KH.cellMon ℤ I) x c s a) (hx' : IsRep y ℤ (KH.cellMon ℤ I) x c' s' a) : s = s' := by
  obtain ⟨e1, F1, ⟨d1, -, -, hv1⟩, h1, rfl⟩ := hx
  obtain ⟨e2, F2, ⟨d2, -, -, hv2⟩, h2, hx'⟩ := hx'
  rw [LocalizedModule.mk_eq] at hx'
  obtain ⟨u, hu⟩ := hx'
  simp only [Submonoid.smul_def, smul_mk, map_int] at hu
  rw [Ideal.Quotient.eq] at hu
  have h0 := aeval_eq_zero_of_mem hu
  have hu0 := cellMon_aeval_ne hI u.2
  rw [map_sub, map_mul, map_mul, map_mul, map_mul, aeval_cmon, aeval_cmon, hv1, hv2] at h0
  have p1 : ∏ k, y ⟨k, c k⟩ ^ e1 k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc k)
  have p2 : ∏ k, y ⟨k, c' k⟩ ^ e2 k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc' k)
  have key : (aeval y (u : MRing ι) * (∏ k, y ⟨k, c' k⟩ ^ e2 k) * ∏ k, y ⟨k, c k⟩ ^ e1 k) * (s - s') = 0 := by
    linear_combination h0
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h (mul_ne_zero (mul_ne_zero hu0 p2) p1)
  · exact sub_eq_zero.mp h
end GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
