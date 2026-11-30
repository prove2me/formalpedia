-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.exists_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:38:18.1696+00:00
-- url     : https://prove2.me/submissions/6aee6cb2-a0b5-4f5e-ada7-b9d85ff32acb

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_02.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinCoordsArithVar
import Definitions.hex_be.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularValuesInAdjoinedField
import Definitions.hex_58.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StandardSmoothChartOfNonzero
import Definitions.hex_cc.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogeneousFormNonvanishingPoint
import Definitions.hex_6a.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultihomogeneousLiftToJoin
import Theorems.hex_b3.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_Giv_exists_homog_family
import Theorems.hex_f4.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_Giv_exists_adjoin_hom
import Theorems.hex_e3.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Giv_seg_eq_mul
import Theorems.hex_66.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Giv_ker_ratio
import Theorems.hex_c3.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_SegreChart_aeval_segForm
import Theorems.hex_18.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_SegreChart_eval_map_int
import Theorems.hex_db.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_SegreChart_segForm_multiHomog
import Theorems.hex_e0.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_SncRes_SegreForm_aeval_const_mul
import Theorems.hex_e9.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_SncRes_SegreForm_eval_map_int
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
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
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.restrictPoints_val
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
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace valR)
open ReciprocityTheory.ChartRestriction.G.Geo.ResK
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint GlobalTheory.CompanionTheory.Ar.SncRes
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open GlobalTheory.CompanionTheory.Ar.SegreChart (segForm aeval_segForm segForm_multiHomog)
open GlobalTheory.CompanionTheory.Ar.SncRes.SegreForm (aeval_const_mul)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (y : (Σ k, ι k) → Ω) {N : ℕ} (E : Fin (N + 1) ≃ ((k : K) → ι k)) (c₀ : Fin (N + 1))
    (hc : ∀ k, y ⟨k, E c₀ k⟩ ≠ 0) (d : ℕ) (Gz : MvPolynomial (Fin (N + 1)) ℤ) (hG : Gz.IsHomogeneous (d + 1))
    (hdiv : (X c₀ : MvPolynomial _ ℤ) ∣ Gz)
    (g₀ : Algebra.adjoin ℚ (Set.range fun j => (∏ k, y ⟨k, E j k⟩) / ∏ k, y ⟨k, E c₀ k⟩))
    (hg₀ : (g₀ : Ω) = aeval (fun j => (∏ k, y ⟨k, E j k⟩) / ∏ k, y ⟨k, E c₀ k⟩) Gz) {M : ℕ} (x' : Fin M → Ω)
    (hloc : ∀ ψ : Algebra.adjoin ℚ (Set.range fun j => (∏ k, y ⟨k, E j k⟩) / ∏ k, y ⟨k, E c₀ k⟩) →+* ℂ, ψ g₀ ≠ 0 →
      ∃ l, x' l ≠ 0 ∧ ∃ b : Algebra.adjoin ℚ (Set.range fun j => (∏ k, y ⟨k, E j k⟩) / ∏ k, y ⟨k, E c₀ k⟩), ψ b ≠ 0 ∧
        ∀ i, ∃ a : Algebra.adjoin ℚ (Set.range fun j => (∏ k, y ⟨k, E j k⟩) / ∏ k, y ⟨k, E c₀ k⟩),
          x' i / x' l * (b : Ω) = a)
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y)) (hne : evC z (segForm E Gz) ≠ 0) :
    ∃ (G : Fin M → MRing ι) (g : K → ℕ), (∀ i, IsMultiHomog (G i) g) ∧
      (∀ i j, x' i * aeval y (G j) = x' j * aeval y (G i)) ∧ ∃ i, evC z (G i) ≠ 0 := by
  classical
  have h0 : (∏ k, y ⟨k, E c₀ k⟩) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hc k
  have hZne : aeval (fun j => ∏ k, z ⟨k, E j k⟩) Gz ≠ 0 := by
    rwa [evC, GlobalTheory.CompanionTheory.Ar.SegreChart.eval_map_int, aeval_segForm] at hne
  have hz0 : (∏ k, z ⟨k, E c₀ k⟩) ≠ 0 := by
    obtain ⟨G', rfl⟩ := hdiv
    intro h
    apply hZne
    rw [map_mul, aeval_X, h, zero_mul]
  obtain ⟨ψ, hψ⟩ := exists_adjoin_hom (fun j => (∏ k, y ⟨k, E j k⟩) / ∏ k, y ⟨k, E c₀ k⟩)
    (fun j => (∏ k, z ⟨k, E j k⟩) / ∏ k, z ⟨k, E c₀ k⟩) (fun P hP => ker_ratio y E c₀ hc hz hz0 P hP)
  have hψg : ψ g₀ ≠ 0 := by
    rw [hψ (map (algebraMap ℤ ℚ) Gz) g₀ (by rw [hg₀, aeval_map_algebraMap]), aeval_map_algebraMap]
    intro h
    apply hZne
    rw [seg_eq_mul z E c₀ hz0, aeval_const_mul hG, h, mul_zero]
  obtain ⟨l, hl, b, hb, hi⟩ := hloc ψ hψg
  choose a ha using hi
  have hsurj : ∀ t : Algebra.adjoin ℚ (Set.range fun j => (∏ k, y ⟨k, E j k⟩) / ∏ k, y ⟨k, E c₀ k⟩),
      ∃ P : MvPolynomial (Fin (N + 1)) ℚ, (t : Ω) = aeval (fun j => (∏ k, y ⟨k, E j k⟩) / ∏ k, y ⟨k, E c₀ k⟩) P := by
    rintro ⟨t, ht⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at ht
    obtain ⟨P, rfl⟩ := ht
    exact ⟨P, rfl⟩
  choose P hP using hsurj
  obtain ⟨m, n, H, hm, hH, e⟩ := exists_homog_family c₀ (fun i => P (a i))
  have hv : ∀ i, aeval y (segForm E (H i)) =
      (∏ k, y ⟨k, E c₀ k⟩) ^ n * ((m : Ω) * (x' i / x' l * (b : Ω))) := fun i => by
    rw [aeval_segForm, seg_eq_mul y E c₀ h0, aeval_const_mul (hH i), e Ω _ (div_self h0) i, ← hP, ← ha i]
  refine ⟨fun i => segForm E (H i), fun _ => n, fun i => segForm_multiHomog E (hH i), fun i j => ?_, l, ?_⟩
  · simp only [hv]
    field_simp
  · have hal : a l = b := Subtype.ext (by rw [← ha l, div_self hl, one_mul])
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    rw [evC, GlobalTheory.CompanionTheory.Ar.SegreChart.eval_map_int, aeval_segForm, seg_eq_mul z E c₀ hz0, aeval_const_mul (hH l),
      e ℂ _ (div_self hz0) l, ← hψ _ (a l) (hP _), hal]
    exact mul_ne_zero (pow_ne_zero _ hz0) (mul_ne_zero hm' hb)
end GlobalTheory.CompanionTheory.Ar.Giv
