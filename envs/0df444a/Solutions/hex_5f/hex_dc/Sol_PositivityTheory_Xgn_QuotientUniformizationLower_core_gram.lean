-- Prove2me | solution 1 for PositivityTheory.Xgn.QuotientUniformizationLower.core_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:17:47.474402+00:00
-- url     : https://prove2.me/submissions/14841ed1-f161-4743-bc24-c8877cfa269c

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_c5.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPushAlongMap
import Definitions.hex_09.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactSphere
import Definitions.hex_28.hex_3c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_QuotientUniformizationLower
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.QuotientUniformizationLower
open scoped ComplexOrder
namespace PositivityTheory.Xgn.QuotientUniformizationLower
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] (core : InnerProductSpace.Core ℂ V) {N : ℕ}
    (b : Fin N → V) (Γ : Matrix (Fin N) (Fin N) ℂ) (hΓ : ∀ i j, Γ i j = core.inner (b i) (b j)) :
    (LinearIndependent ℂ b → Γ.PosDef) ∧
      ∀ c : Fin N → ℂ, star c ⬝ᵥ (Γ *ᵥ c) = core.inner (∑ i, c i • b i) (∑ i, c i • b i) := by
  have hzl : ∀ y : V, core.inner 0 y = 0 := fun y => by
    have h := core.smul_left 0 y 0
    simpa using h
  have hsl : ∀ (s : Finset (Fin N)) (f : Fin N → V) (y : V),
      core.inner (∑ i ∈ s, f i) y = ∑ i ∈ s, core.inner (f i) y := by
    intro s f y
    induction s using Finset.induction_on with
    | empty => simpa using hzl y
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, core.add_left, ih]
  have hconj : ∀ x y : V, core.inner x y = starRingEnd ℂ (core.inner y x) := fun x y =>
    (core.conj_inner_symm x y).symm
  have hsr : ∀ (s : Finset (Fin N)) (f : Fin N → V) (x : V),
      core.inner x (∑ i ∈ s, f i) = ∑ i ∈ s, core.inner x (f i) := by
    intro s f x
    rw [hconj, hsl, map_sum]
    exact Finset.sum_congr rfl fun i _ => (hconj x (f i)).symm
  have hsmr : ∀ (x y : V) (r : ℂ), core.inner x (r • y) = r * core.inner x y := by
    intro x y r
    rw [hconj, core.smul_left, map_mul, ← hconj]
    simp
  have hid : ∀ c : Fin N → ℂ, star c ⬝ᵥ (Γ *ᵥ c) = core.inner (∑ i, c i • b i) (∑ i, c i • b i) := by
    intro c
    rw [hsl]
    simp only [dotProduct, mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [core.smul_left, hsr, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsmr, hΓ, Complex.star_def]
    ring
  refine ⟨fun hli => ?_, hid⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun c hc => ?_⟩
  · rw [hΓ, hΓ]
    exact core.conj_inner_symm (b i) (b j)
  · rw [hid]
    set x := ∑ i, c i • b i with hxdef
    have hx : x ≠ 0 := by
      intro h0
      apply hc
      funext i
      exact Fintype.linearIndependent_iff.1 hli c h0 i
    have him : (core.inner x x).im = 0 := by
      have h := congrArg Complex.im (core.conj_inner_symm x x)
      simp at h
      linarith
    have hre : 0 < (core.inner x x).re := by
      have h1 := core.re_inner_nonneg x
      rcases h1.lt_or_eq with h | h
      · exact h
      · exfalso
        apply hx
        apply core.definite
        exact Complex.ext (by simpa using h.symm) (by simpa using him)
    rw [Complex.pos_iff]
    exact ⟨hre, him.symm⟩
end PositivityTheory.Xgn.QuotientUniformizationLower
