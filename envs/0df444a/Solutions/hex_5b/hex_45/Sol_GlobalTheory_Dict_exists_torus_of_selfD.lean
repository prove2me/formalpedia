-- Prove2me | solution 1 for GlobalTheory.Dict.exists_torus_of_selfD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:18:30.899175+00:00
-- url     : https://prove2.me/submissions/48aabd52-5460-494c-98d7-2f91ac7b4727

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_b7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PeriodTorusConstantEqBase
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfSelfD
import Theorems.hex_f5.hex_27.Thm_GlobalTheory_Dict_SelfTorus_perf
import Theorems.hex_19.hex_61.Thm_GlobalTheory_Dict_SelfTorus_exists_basis_of_full
import Theorems.hex_f2.hex_7e.Thm_GlobalTheory_Dict_SelfTorus_scaleEquiv_apply
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_dc.hex_7e.Thm_GlobalTheory_Dict_hx_laws
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_27.hex_94.Thm_GlobalTheory_SW_TensLat_span_of_selfD
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory.PerTorus GlobalTheory.TorusAtAssembly GlobalTheory.Dict.SelfTorus
namespace GlobalTheory.Dict
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r), IsSympl X bas → ∀ w : 𝓞 E, (w : E) + cc (w : E) = 1 → ∀ L : Lt E r, SelfD X L → ∀ x ∈ X.dom, X.IsOrtho x → ∀ t : ℝ, 0 < t → (∀ τ, X.c τ = t) → ∃ (T : I2.PT E) (ψ : (Fin g → ℂ) ≃ₗ[ℂ] I2.Vsp T.dim) (e : Fin g ≃ I2.Idx T.dim), T.r = r ∧ (∀ z z', I2.Hf (ψ z) (ψ z') = hx X bas idx x z z') ∧ (∀ ga, ga ∈ T.L ↔ ∃ u ∈ L, ga = ψ (pv X idx x u)) ∧ (∀ (a : 𝓞 E) u, ψ (pv X idx x ((a : E) • u)) = I2.act a (ψ (pv X idx x u))) ∧ (∀ ga ∈ T.L, (T.eps ga : ℝ) = Real.cos (Real.pi * (I2.Hf ga (I2.act w ga)).im)) ∧ (∀ j, (e j).1 = rowType X (idx j) ∧ ψ (Pi.single j 1) = ((Real.sqrt t : ℝ) : ℂ) • EuclideanSpace.single (e j) (1 : ℂ)) := by
  intro E _ _ _ r X g bas idx hs w hw L hL x hxd ho t ht hc
  classical
  have hspL := TensLat.span_of_selfD X hL
  have coe_smul_mem_lemma_2 : ∀ (c : 𝓞 E) {w : Fin r → E}, w ∈ L → (c : E) • w ∈ L := by
    intro c w hw
    have h := L.smul_mem c hw
    rw [← algebraMap_smul E c w] at h
    exact h
  obtain ⟨b, hb⟩ := exists_basis_of_full ho hL.1 hspL

  have hint : ∀ u ∈ L, ∀ v ∈ L, ∃ k : ℤ, EF X u v = k := fun u hu => (hL.2 u).1 hu
  have him : ∀ u v, (I2.Hf (scaled X x u) (scaled X x v)).im = EF X u v :=
    fun u v => im_Hf_scaled ho u v
  have hw' : ((1 - w : 𝓞 E) : E) = cc (w : E) := by
    push_cast
    exact (eq_sub_of_add_eq' hw).symm
  have stable : ∀ (α : 𝓞 E) (y : I2.Vsp (dimPer X)), y ∈ I2.lat b → I2.act α y ∈ I2.lat b := by
    intro α y hy
    obtain ⟨v, hv, rfl⟩ := (hb y).1 hy
    exact (hb _).2 ⟨(α : E) • v, coe_smul_mem_lemma_2 α hv, scaled_smul X x α v⟩
  have par : ∀ y ∈ I2.lat b, ∀ z ∈ I2.lat b, ∃ k : ℤ,
      (I2.Hf y (I2.act w z)).im - (I2.Hf y (I2.act (1 - w) z)).im - (I2.Hf y z).im = 2 * k := by
    intro y hy z hz
    obtain ⟨u, hu, rfl⟩ := (hb y).1 hy
    obtain ⟨v, hv, rfl⟩ := (hb z).1 hz
    obtain ⟨k1, hk1⟩ := hint u hu _ (coe_smul_mem_lemma_2 w hv)
    obtain ⟨k2, hk2⟩ := hint u hu v hv
    refine ⟨k1 - k2, ?_⟩
    rw [← scaled_smul, ← scaled_smul, him, him, him]
    have h3 : EF X u (((1 - w : 𝓞 E) : E) • v) = EF X u v - EF X u ((w : E) • v) := by
      have h4 : ((1 - w : 𝓞 E) : E) • v = v - (w : E) • v := by
        push_cast
        rw [sub_smul, one_smul]
      rw [h4]
      exact map_sub (EFBil X u) v ((w : E) • v)
    rw [h3, hk1, hk2]
    push_cast
    ring
  have perfect : ∀ φ : I2.lat b →+ ℤ, ∃ y ∈ I2.lat b, ∀ z : I2.lat b,
      (φ z : ℝ) = (I2.Hf y (z : I2.Vsp (dimPer X))).im := by
    intro φ
    let j : L →+ I2.lat b := AddMonoidHom.mk'
      (fun v => ⟨scaled X x v, (hb _).2 ⟨v, v.2, rfl⟩⟩) (fun a c => by ext; simp)
    obtain ⟨u, hu, hφ⟩ := perf hs hL (φ.comp j)
    refine ⟨scaled X x u, (hb _).2 ⟨u, hu, rfl⟩, fun z => ?_⟩
    obtain ⟨v, hv, hz⟩ := (hb z).1 z.2
    have hzj : z = j ⟨v, hv⟩ := Subtype.ext hz.symm
    have h1 := hφ ⟨v, hv⟩
    rw [hzj, show ((j ⟨v, hv⟩ : I2.lat b) : I2.Vsp (dimPer X)) = scaled X x v from rfl, him]
    exact_mod_cast h1
  let T : I2.PT E := TorusAtAssembly.torus r (dimPer_add X) hw' stable par perfect
  let e : Fin g ≃ I2.Idx (dimPer X) := idx.trans (rowEquiv X).symm
  have hst : ((Real.sqrt t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 ht).ne'
  let ψ := scaleEquiv e ((Real.sqrt t : ℝ) : ℂ) hst

  have hψ : ∀ u, ψ (pv X idx x u) = scaled X x u := by
    intro u
    ext i
    rw [scaleEquiv_apply, scaled_apply, hc]
    simp [e, pv]
  have hH : ∀ z z', I2.Hf (ψ z) (ψ z') =
      hermForm ((t : ℂ) • (1 : Matrix (Fin g) (Fin g) ℂ)) z z' := by
    intro z z'
    have hs2 : ((Real.sqrt t : ℝ) : ℂ) * (starRingEnd ℂ) ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]
    simp only [I2.Hf, ψ, scaleEquiv_apply]
    rw [e.symm.sum_comp (fun j => ((Real.sqrt t : ℝ) : ℂ) * z j *
      (starRingEnd ℂ) (((Real.sqrt t : ℝ) : ℂ) * z' j))]
    simp only [hermForm, dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      Pi.star_apply, smul_eq_mul, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def]
    linear_combination (z j * (starRingEnd ℂ) (z' j)) * hs2
  refine ⟨T, ψ, e, rfl, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro z z'
    obtain ⟨-, -, -, -, -, -, huniq, -⟩ := GlobalTheory.Dict.hx_laws E r X g bas idx 0 hs ⟨0, rfl⟩ x hxd
    refine (hH z z').trans ((huniq L hspL).2 _ ?_ ?_ z z')
    · simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
    · intro u _ v _
      rw [← hH, hψ, hψ, him]
  · intro ga
    refine (hb ga).trans ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, ?_⟩, fun ⟨v, hv, h⟩ => ⟨v, hv, ?_⟩⟩
    · exact h.symm.trans (hψ v).symm
    · exact (hψ v).symm.trans h.symm
  · intro a u
    exact (hψ _).trans ((scaled_smul X x a u).trans (congrArg (I2.act a) (hψ u).symm))
  · intro ga hga
    obtain ⟨u, hu, rfl⟩ := (hb ga).1 hga
    obtain ⟨k, hk⟩ := hint u hu _ (coe_smul_mem_lemma_2 w hu)
    have hk' : (I2.Hf (scaled X x u) (I2.act w (scaled X x u))).im = (k : ℝ) := by
      rw [← scaled_smul, him, hk]
      push_cast
      rfl
    show ((TorusAtAssembly.sgnFloor (I2.Hf (scaled X x u) (I2.act w (scaled X x u))).im : ℤ) : ℝ) = _
    rw [hk', TorusAtAssembly.sgnFloor_cos]
    exact congrArg (fun s => Real.cos (Real.pi * s)) hk'.symm
  · intro j
    refine ⟨?_, ?_⟩
    · have h := rowType_rowEquiv X ((rowEquiv X).symm (idx j))
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    · show scaleEquiv e _ hst (Pi.single j 1) = ((Real.sqrt t : ℝ) : ℂ) • EuclideanSpace.single (e j) (1 : ℂ)
      ext i
      rw [scaleEquiv_apply]
      by_cases h : i = e j
      · subst h
        simp
      · have h' : e.symm i ≠ j := fun h' => h (by rw [← h', Equiv.apply_symm_apply])
        simp [h, h']
end GlobalTheory.Dict
