-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.chiProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:36:32.600522+00:00
-- url     : https://prove2.me/submissions/51efdce0-8d07-45fa-86b1-a9efa6b6fe23

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_fd.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_ChiVal
import Definitions.hex_95.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_HsCast
import Definitions.hex_1f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinprodLocalDifferentIdealNormEqDiscr
import Definitions.hex_34.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableLipschitzLatticeNormPowSummand
import Definitions.hex_1e.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_ChiProd
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_6d.hex_c8.Thm_GlobalTheory_LipschitzTR_LhsSum_prod_realEmb_eq_norm
import Theorems.hex_61.hex_2f.Thm_GlobalTheory_LipschitzTR_remb_apply
import Theorems.hex_80.hex_4c.Thm_GlobalTheory_LocalDifferentProduct_finprod_card_quot_map
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
import Theorems.hex_49.hex_e6.Thm_UpperTheory_V_Z_Sym_Glob_chiVal
import Theorems.hex_d0.hex_43.Thm_UpperTheory_V_Z_Sym_Glob_recip
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LipschitzTR.remb_apply
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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


section
open NumberField UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
private theorem hs_real {d x : ℝ} (hd : d < 0) : Loc.hs d x * ((|x| : ℝ) : ℂ) = (x : ℂ) := by
  unfold Loc.hs
  rcases le_or_gt 0 x with h | h
  · rw [if_pos ⟨√x, 0, by rw [Real.sq_sqrt h]; ring⟩, abs_of_nonneg h, one_mul]
  · rw [if_neg (by rintro ⟨a, b, e⟩; nlinarith [sq_nonneg a, sq_nonneg b]), abs_of_neg h]
    push_cast
    ring
private theorem real_prod {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {Δ : F} (hΔ : ∀ σ : F →+* ℝ, σ Δ < 0) (x : F) :
    (∏ σ : F →+* ℝ, Loc.hs (σ Δ) (σ x)) * ((|Algebra.norm ℚ x| : ℚ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
  have hN := GlobalTheory.LipschitzTR.LhsSum.prod_realEmb_eq_norm x
  have h1 : ((|Algebra.norm ℚ x| : ℚ) : ℂ) = ∏ σ : F →+* ℝ, ((|σ x| : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ratCast, Rat.cast_abs, ← hN, Finset.abs_prod]
    push_cast
    rfl
  have h2 : ((Algebra.norm ℚ x : ℚ) : ℂ) = ∏ σ : F →+* ℝ, ((σ x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ratCast, ← hN]
    push_cast
    rfl
  rw [h1, h2, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun σ _ => hs_real (hΔ σ)
private theorem delta_ne {F : Type} [Field F] [NumberField F] {Δ : F} {D : Dat Δ} (h : D.Ok) : Δ ≠ 0 := by
  intro hΔ
  haveI := h.real
  have h0 : ∏ τ : F →+* ℝ, τ 0 = 0 := by
    rw [GlobalTheory.LipschitzTR.LhsSum.prod_realEmb_eq_norm]
    simp
  obtain ⟨σ, -, -⟩ := Finset.prod_eq_zero_iff.mp h0
  have hσ := h.neg σ
  rw [hΔ, map_zero] at hσ
  exact lt_irrefl _ hσ
private theorem int_case {F : Type} [Field F] [NumberField F] {Δ : F} {D : Dat Δ} (h : D.Ok) (z : Fˣ) (a : 𝓞 F)
    (ha : (a : F) = z) :
    (Function.mulSupport fun v : Pl F => (D.χ v (Units.map (cv v : F →* Kv v) z) : ℂ)).Finite ∧
    (∏ᶠ v, (D.χ v (Units.map (cv v : F →* Kv v) z) : ℂ)) = ((Algebra.norm ℚ (z : F) : ℚ) : ℂ)⁻¹ := by
  haveI := h.real
  have hz : (z : F) ≠ 0 := z.ne_zero
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hz
    rw [← ha]
    rfl
  obtain ⟨hfin, hrec⟩ := recip F Δ (z : F) (delta_ne h) hz
  have hval : ∀ v : Pl F, (D.χ v (Units.map (cv v : F →* Kv v) z) : ℂ) =
      Loc.hs (cv v Δ) (cv v (z : F)) / (Nat.card (Ov v ⧸ Ideal.span {algebraMap (𝓞 F) (Ov v) a}) : ℂ) := by
    intro v
    rw [chiVal F Δ D h v _ (algebraMap (𝓞 F) (Ov v) a) (by rw [Units.coe_map, ← ha]; rfl)]
    rfl
  obtain ⟨cfin, cprod⟩ := GlobalTheory.LocalDifferentProduct.finprod_card_quot_map (K := F) (I := Ideal.span {a})
    (by simpa using ha0)
  simp only [Ideal.map_span, Set.image_singleton] at cfin cprod
  have cfinC : (Function.mulSupport fun v : Pl F =>
      (Nat.card (Ov v ⧸ Ideal.span {algebraMap (𝓞 F) (Ov v) a}) : ℂ)).Finite := by
    have e := Function.mulSupport_comp_eq (Nat.cast : ℕ → ℂ) (fun {n} => Nat.cast_eq_one)
      (fun v : Pl F => Nat.card (Ov v ⧸ Ideal.span {algebraMap (𝓞 F) (Ov v) a}))
    rw [Function.comp_def] at e
    rw [e]
    exact cfin
  rw [funext hval]
  refine ⟨(hfin.union cfinC).subset (Function.mulSupport_div _ _), ?_⟩
  rw [finprod_div_distrib hfin cfinC, hrec]
  have hcard : (∏ᶠ v : Pl F, (Nat.card (Ov v ⧸ Ideal.span {algebraMap (𝓞 F) (Ov v) a}) : ℂ)) =
      ((|Algebra.norm ℚ (z : F)| : ℚ) : ℂ) := by
    have e := (Nat.castRingHom ℂ : ℕ →* ℂ).map_finprod cfin
    simp only [MonoidHom.coe_coe, Nat.coe_castRingHom] at e
    rw [← e, cprod, Ideal.absNorm_span_singleton, ← ha, ← Algebra.coe_norm_int]
    rw [Nat.cast_natAbs, ← Int.cast_abs, Rat.cast_intCast]
  rw [hcard]
  have hp := real_prod h.neg (z : F)
  have hn : ((Algebra.norm ℚ (z : F) : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hz)
  have hA : ((|Algebra.norm ℚ (z : F)| : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hz)
  have hAA : ((|Algebra.norm ℚ (z : F)| : ℚ) : ℂ) * ((|Algebra.norm ℚ (z : F)| : ℚ) : ℂ) =
      ((Algebra.norm ℚ (z : F) : ℚ) : ℂ) * ((Algebra.norm ℚ (z : F) : ℚ) : ℂ) := by
    exact_mod_cast abs_mul_abs_self (Algebra.norm ℚ (z : F))
  calc (∏ σ : F →+* ℝ, Loc.hs (σ Δ) (σ (z : F))) / ((|Algebra.norm ℚ (z : F)| : ℚ) : ℂ)
      = (∏ σ : F →+* ℝ, Loc.hs (σ Δ) (σ (z : F))) * ((|Algebra.norm ℚ (z : F)| : ℚ) : ℂ) /
          (((|Algebra.norm ℚ (z : F)| : ℚ) : ℂ) * ((|Algebra.norm ℚ (z : F)| : ℚ) : ℂ)) := by
        rw [mul_div_mul_right _ _ hA]
    _ = ((Algebra.norm ℚ (z : F) : ℚ) : ℂ) /
          (((Algebra.norm ℚ (z : F) : ℚ) : ℂ) * ((Algebra.norm ℚ (z : F) : ℚ) : ℂ)) := by
        rw [hp, hAA]
    _ = ((Algebra.norm ℚ (z : F) : ℚ) : ℂ)⁻¹ := by
        rw [div_mul_cancel_left₀ hn]
end

set_option autoImplicit false
open NumberField UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution :
    UpperTheory.V.Z.Sym.Glob.ChiProd := by
  intro F _ _ Δ D h z
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (𝓞 F) (z : F)
  have hb0 : algebraMap (𝓞 F) F b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have ha0 : algebraMap (𝓞 F) F a ≠ 0 := by
    intro h0
    apply z.ne_zero
    rw [← hab, h0, zero_div]
  have hz : z = Units.mk0 _ ha0 * (Units.mk0 _ hb0)⁻¹ := by
    ext
    simp [← hab, div_eq_mul_inv]
  obtain ⟨fa, pa⟩ := int_case h (Units.mk0 _ ha0) a rfl
  obtain ⟨fb, pb⟩ := int_case h (Units.mk0 _ hb0) b rfl
  have hf : ∀ v : Pl F, (D.χ v (Units.map (cv v : F →* Kv v) z) : ℂ) =
      (D.χ v (Units.map (cv v : F →* Kv v) (Units.mk0 _ ha0)) : ℂ) /
        (D.χ v (Units.map (cv v : F →* Kv v) (Units.mk0 _ hb0)) : ℂ) := by
    intro v
    rw [hz, map_mul, map_inv, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
  have hinv : Algebra.norm ℚ ((algebraMap (𝓞 F) F b)⁻¹) = (Algebra.norm ℚ (algebraMap (𝓞 F) F b))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, inv_mul_cancel₀ hb0, map_one]
  rw [finprod_congr hf, finprod_div_distrib fa fb, pa, pb, hz]
  simp [map_mul, hinv, div_eq_mul_inv, mul_comm]
end UpperTheory.V.Z.Sym.Glob
