-- Prove2me | solution 1 for GlobalTheory.HeckeInfExp.hasInfExp_of_chrEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:06:27.875007+00:00
-- url     : https://prove2.me/submissions/768972d3-e6d1-4fb6-b12d-3e86c153ec6f

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_6a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqOneOfTrivialFinitePartOne
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoInfMulProd
import Theorems.hex_00.hex_49.Thm_GlobalTheory_HeckeInfExp_eq_inf
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_56.hex_c6.Thm_GlobalTheory_FockCompare_comp_incA
import Theorems.hex_2e.hex_3f.Thm_GlobalTheory_FockCompare_continuous_comp
import Theorems.hex_54.hex_a1.Thm_GlobalTheory_HeckeFinTrivial_eq_one_of_trivial_on_finite
import Theorems.hex_c5.hex_45.Thm_GlobalTheory_IdeleParts_congr_open_and_parts
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_84.hex_45.Thm_GlobalTheory_Member_infiniteAdele_bijective
import Theorems.hex_a4.hex_7b.Thm_GlobalTheory_PlaceIdem_parts_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HeckeInfExp
private theorem coe_circle_exp_arg_eq_div_norm (z : ℂˣ) :
    ((Circle.exp (Complex.arg (z : ℂ)) : Circle) : ℂ) = (z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ) := by
  rw [Circle.coe_exp]
  have hn : ((‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr (Units.ne_zero z))
  rw [eq_div_iff hn]
  linear_combination Complex.norm_mul_exp_arg_mul_I (z : ℂ)
end GlobalTheory.HeckeInfExp
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeInfExp
set_option maxHeartbeats 1000000
open GlobalTheory.FockCompare GlobalTheory.HeckeFinTrivial
namespace GlobalTheory.HeckeInfExp
theorem _root_.solution : ∀ (D : D7) (c : (AE D)ˣ →* Circle) (χ : Formalism.L2.Host.HChar D.host.E) (a : D.what₂.Tau → ℚ), ChrEq c χ → χ.HasInfQ (tauE D) a → ∀ τ, HasInfExp D c τ (a τ) := by
  intro D c χ a hc hχ τ
  obtain ⟨n, hn, hinf⟩ := hχ
  unfold HasInfExp AllSome
  refine ⟨n τ, hn τ, ?_, ?_⟩
  · obtain ⟨⟨θ0, hθ0⟩, -⟩ := GlobalTheory.Member.infiniteAdele_bijective D
    exact ⟨fun ρ => θ0 (tauE D ρ), fun ρ => hθ0 (tauE D ρ)⟩
  intro θ hθ x hx1 hx2
  obtain ⟨-, A, B, hA, -, hAB, hAparts, hBparts⟩ := GlobalTheory.IdeleParts.congr_open_and_parts D

  let e : ℂˣ →* Circle := MonoidHom.mk' (fun z => Circle.exp (Complex.arg (z : ℂ))) (by
    intro z w
    apply Circle.ext
    rw [Circle.coe_mul, coe_circle_exp_arg_eq_div_norm, coe_circle_exp_arg_eq_div_norm, coe_circle_exp_arg_eq_div_norm, Units.val_mul, norm_mul,
      Complex.ofReal_mul, div_mul_div_comm])

  let h : D.what₂.Tau → ((AE D)ˣ →* Circle) := fun ρ =>
    (zpowGroupHom (n ρ)).comp (e.comp (Units.map ((θ ρ).comp (infPart D)).toMonoidHom))
  let g : (AE D)ˣ →* Circle := c.comp A * (∏ ρ, h ρ)⁻¹
  have hcoe : ∀ (z : (AE D)ˣ) (ρ : D.what₂.Tau), ((h ρ z : Circle) : ℂ) =
      (θ ρ (infPart D (z : AE D)) / ((‖θ ρ (infPart D (z : AE D))‖ : ℝ) : ℂ)) ^ (n ρ) := by
    intro z ρ
    show ((Circle.exp (Complex.arg ((Units.map ((θ ρ).comp (infPart D)).toMonoidHom z : ℂˣ) : ℂ)) ^ (n ρ) :
      Circle) : ℂ) = _
    rw [Circle.coe_zpow, coe_circle_exp_arg_eq_div_norm]
    rfl
  have hprodv : ∀ z : (AE D)ˣ, (((∏ ρ, h ρ) z : Circle) : ℂ) = ∏ ρ, ((h ρ z : Circle) : ℂ) := by
    intro z
    rw [MonoidHom.finsetProd_apply]
    exact map_prod Circle.coeHom (fun ρ => h ρ z) Finset.univ
  have hne : ∀ (z : (AE D)ˣ) (ρ : D.what₂.Tau), θ ρ (infPart D (z : AE D)) ≠ 0 := fun z ρ =>
    ((z.isUnit.map (infPart D)).map (θ ρ)).ne_zero
  have hcont_h : ∀ ρ, Continuous (h ρ) := by
    intro ρ
    apply continuous_induced_rng.mpr
    show Continuous fun z : (AE D)ˣ => ((h ρ z : Circle) : ℂ)
    simp_rw [hcoe]
    have hc1 : Continuous fun z : (AE D)ˣ => θ ρ (infPart D (z : AE D)) :=
      (continuous_comp hθ ρ).comp Units.continuous_val
    have hc2 : Continuous fun z : (AE D)ˣ => ((‖θ ρ (infPart D (z : AE D))‖ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_norm.comp hc1)
    have hn2 : ∀ z : (AE D)ˣ, ((‖θ ρ (infPart D (z : AE D))‖ : ℝ) : ℂ) ≠ 0 := fun z => by
      exact_mod_cast (norm_ne_zero_iff.mpr (hne z ρ))
    exact (hc1.div hc2 hn2).zpow₀ (n ρ) fun z => Or.inl (div_ne_zero (hne z ρ) (hn2 z))
  have hP : Continuous fun z => (∏ ρ, h ρ) z := by
    simp_rw [MonoidHom.finsetProd_apply]
    exact continuous_finsetProd _ fun ρ _ => hcont_h ρ
  have hg_cont : Continuous g := by
    show Continuous fun z => c (A z) * ((∏ ρ, h ρ) z)⁻¹
    exact (hc.1.1.comp hA).mul hP.inv
  have hg_E : ∀ k : D.host.Eˣ, g (Units.map (incA D).toMonoidHom k) = 1 := by
    intro k
    have hAu : ((c (A (Units.map (incA D).toMonoidHom k)) : Circle) : ℂ) = ((χ.inf k : ℂˣ) : ℂ) := by
      refine eq_inf D c χ hc k _ (B (Units.map (incA D).toMonoidHom k)) (hAB _) (hBparts _).1 ?_
      rw [(hBparts _).2]
      show (Algebra.TensorProduct.map (sndA D.host.F) (AlgHom.id D.host.F D.host.E))
        ((1 : AF D.host.F) ⊗ₜ[D.host.F] (k : D.host.E)) = _
      rw [Algebra.TensorProduct.map_tmul, map_one]
      rfl
    have hθk : ∀ ρ, θ ρ (infPart D ((Units.map (incA D).toMonoidHom k : (AE D)ˣ) : AE D)) =
        tauE D ρ (k : D.host.E) := fun ρ => comp_incA hθ ρ (k : D.host.E)
    apply Circle.ext
    show ((c (A (Units.map (incA D).toMonoidHom k)) * ((∏ ρ, h ρ) (Units.map (incA D).toMonoidHom k))⁻¹ :
      Circle) : ℂ) = ((1 : Circle) : ℂ)
    rw [Circle.coe_mul, Circle.coe_inv, hprodv, hAu, Circle.coe_one]
    simp_rw [hcoe, hθk]
    rw [← hinf k]
    exact mul_inv_cancel₀ (Units.ne_zero _)
  have hg_fin : ∀ z : (AE D)ˣ, infPart D (z : AE D) = 1 → g z = 1 := by
    intro z hz
    have hA1 : A z = 1 := Units.ext (GlobalTheory.PlaceIdem.parts_inj D _ _
      (by rw [(hAparts z).1, hz, Units.val_one, map_one]) (by rw [(hAparts z).2, Units.val_one, map_one]))
    apply Circle.ext
    show ((c (A z) * ((∏ ρ, h ρ) z)⁻¹ : Circle) : ℂ) = ((1 : Circle) : ℂ)
    rw [hA1, map_one, one_mul, Circle.coe_inv, hprodv]
    simp_rw [hcoe, hz, map_one, norm_one, Complex.ofReal_one, div_one, one_zpow, Finset.prod_const_one,
      inv_one, Circle.coe_one]
  have hg1 := eq_one_of_trivial_on_finite D g ⟨hg_cont, hg_E⟩ hg_fin
  have hB1 : B x = 1 := Units.ext (GlobalTheory.PlaceIdem.parts_inj D _ _
    (by rw [(hBparts x).1, Units.val_one, map_one]) (by rw [(hBparts x).2, hx1, Units.val_one, map_one]))
  have hxA : x = A x := by
    have hx := hAB x
    rw [hB1, mul_one] at hx
    exact hx
  have hcx : ((c x : Circle) : ℂ) = (((∏ ρ, h ρ) x : Circle) : ℂ) := by
    have hgx : c (A x) * ((∏ ρ, h ρ) x)⁻¹ = 1 := hg1 x
    rw [← hxA] at hgx
    rw [mul_inv_eq_one.mp hgx]
  rw [hcx, hprodv, Finset.prod_eq_single τ]
  · exact hcoe x τ
  · intro ρ _ hρ
    rw [hcoe, hx2 ρ hρ, norm_one, Complex.ofReal_one, div_one, one_zpow]
  · intro hτ
    exact absurd (Finset.mem_univ τ) hτ
end GlobalTheory.HeckeInfExp
