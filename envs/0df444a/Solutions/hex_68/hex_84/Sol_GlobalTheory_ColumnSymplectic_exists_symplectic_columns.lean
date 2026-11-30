-- Prove2me | solution 1 for GlobalTheory.ColumnSymplectic.exists_symplectic_columns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:56:47.124261+00:00
-- url     : https://prove2.me/submissions/bdf113c9-eba0-4a33-81bd-4aed6be384c4

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_61.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplecticActionOfPeriodLatticeMap
import Definitions.hex_da.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRationalSymplecticUnitaryColumns
import Theorems.hex_7f.hex_6c.Thm_GlobalTheory_ColumnSymplectic_blk_mul
import Theorems.hex_84.hex_24.Thm_GlobalTheory_ColumnSymplectic_blk_one
import Theorems.hex_b0.hex_ca.Thm_GlobalTheory_ColumnSymplectic_blk_mulVec
import Theorems.hex_0f.hex_42.Thm_GlobalTheory_ColumnSymplectic_blk_mem_siegel
import Theorems.hex_75.hex_44.Thm_GlobalTheory_ColumnSymplectic_colMap_form
import Theorems.hex_c3.hex_ea.Thm_GlobalTheory_ColumnSymplectic_det_actM
import Theorems.hex_e4.hex_67.Thm_GlobalTheory_ColumnSymplectic_per_mul
import Theorems.hex_77.hex_fe.Thm_GlobalTheory_ColumnSymplectic_conj_mulVec
import Theorems.hex_4c.hex_23.Thm_GlobalTheory_SW_crd_vecQ
import Theorems.hex_de.hex_ee.Thm_GlobalTheory_SW_hMat_mulVec_per_crd
import Theorems.hex_6a.hex_68.Thm_GlobalTheory_SymplecticPeriods_exists_symplectic_action
import Theorems.hex_3e.hex_67.Thm_GlobalTheory_ThFr_isUnit_det_hMat
import Theorems.hex_41.hex_94.Thm_GlobalTheory_ThFr_tauMat_im_posDef
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.SW GlobalTheory.Phase
open scoped ComplexConjugate Classical Kronecker
open GlobalTheory GlobalTheory.ColumnSymplectic
variable {n g : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.ColumnSymplectic
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ h : Matrix (Fin n) (Fin n) E, ccT h * h = 1 → ∃ s ∈ Matrix.symplecticGroup (Fin n × Fin g) ℚ, ∀ x ∈ X.dom, tauMat X bas idx x ∈ Siegel (Fin g) ∧ spAct s (blk n (tauMat X bas idx x)) = blk n (tauMat X bas idx x) ∧ (spDen s (blk n (tauMat X bas idx x))).det * ∏ i : Fin g, rowType X (idx i) h.det = 1 ∧ ∀ z : Fin n → Fin g → ℂ, (fun p : Fin n × Fin g => (hMat X bas idx x *ᵥ z p.1) p.2) ᵥ* (spDen s (blk n (tauMat X bas idx x)))⁻¹ = fun p : Fin n × Fin g => (hMat X bas idx x *ᵥ Dict.hAct X idx h z p.1) p.2 := by
  intro E _ _ _ r X g bas idx n hs _ h hu
  have hcrd : ∀ (w : (Fin n × Fin g → ℚ) × (Fin n × Fin g → ℚ)) (k : Fin n),
      crd X bas (famOf bas w k) = Sum.elim (fun i => w.1 (k, i)) fun i => w.2 (k, i) := by
    intro w k
    simp only [famOf]
    exact crd_vecQ hs _
  obtain ⟨s, hsS, hact⟩ := GlobalTheory.SymplecticPeriods.exists_symplectic_action (Fin n × Fin g)
    (colMap hs h) (colMap_form hs hu)
  refine ⟨s, hsS, fun x hx => ?_⟩
  have hT : tauMat X bas idx x ∈ Siegel (Fin g) :=
    ⟨tauMat_isSymm (idx := idx) hs hx, tauMat_im_posDef (idx := idx) hs hx⟩
  have hB := blk_mem_siegel (n := n) hT
  have hUnit := isUnit_det_hMat (idx := idx) hs hx
  have key : ∀ u : (Fin n × Fin g → ℚ) × (Fin n × Fin g → ℚ),
      (blk n (hMat X bas idx x) * actM idx h * blk n (hMat X bas idx x)⁻¹) *ᵥ
          (qv u.1 + blk n (tauMat X bas idx x) *ᵥ qv u.2) =
        qv (colMap hs h u).1 + blk n (tauMat X bas idx x) *ᵥ qv (colMap hs h u).2 := by
    intro u
    have ea : qv u.1 + blk n (tauMat X bas idx x) *ᵥ qv u.2 =
        fun p : Fin n × Fin g =>
          (hMat X bas idx x *ᵥ (fun k => per X x (famOf bas u k) ∘ idx) p.1) p.2 := by
      funext p
      rw [hMat_mulVec_per_crd idx hs hx, Pi.add_apply, blk_mulVec]
      simp only [Pi.add_apply, hcrd, Sum.elim_inl, Sum.elim_inr]
      rfl
    rw [ea, conj_mulVec idx hs hx h (fun k => per X x (famOf bas u k) ∘ idx)]
    funext p
    rw [← per_mul idx x h (famOf bas u) p.1, hMat_mulVec_per_crd idx hs hx, Pi.add_apply,
      Pi.add_apply, blk_mulVec]
    rfl
  obtain ⟨e1, e2⟩ := hact _ hB _ _ hB.1 key
  have hdetM : (blk n (hMat X bas idx x) * actM idx h * blk n (hMat X bas idx x)⁻¹).det =
      ∏ i, rowType X (idx i) h.det := by
    rw [det_mul, det_mul, mul_right_comm, ← det_mul, blk_mul, mul_nonsing_inv _ hUnit, blk_one,
      det_one, one_mul, det_actM]
  have hdeth : h.det ≠ 0 := by
    have := congrArg Matrix.det hu
    rw [det_mul, det_one] at this
    exact right_ne_zero_of_mul_eq_one this
  have hP : ∏ i, rowType X (idx i) h.det ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (map_ne_zero _).mpr hdeth
  rw [e2, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv'] at hdetM
  have hD : (spDen s (blk n (tauMat X bas idx x))).det ≠ 0 := by
    intro hz
    rw [hz, _root_.inv_zero] at hdetM
    exact hP hdetM.symm
  refine ⟨hT, e1.symm, ?_, fun z => ?_⟩
  · rw [← hdetM, mul_inv_cancel₀ hD]
  · rw [← mulVec_transpose, ← e2]
    exact conj_mulVec idx hs hx h z
end GlobalTheory.ColumnSymplectic
