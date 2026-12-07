-- Prove2me | solution 1 for GlobalTheory.ArFormMul.isArForm_fn_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:27:03.536507+00:00
-- url     : https://prove2.me/submissions/55ef6dda-3cc0-4e10-9c70-9fdb08ab1107

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_f9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormMul
import Definitions.hex_60.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArakelovFormMulFunction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_64.hex_ac.Thm_GlobalTheory_CxForm_FormMul_isForm_mul
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar BottChern ArRing ArChow HolAtlas Alt IsType IsReal dens chPart tdPart hermMat eval₂ bas relCot dRel IsRelAcyclic IsGenSmooth)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
set_option autoImplicit false
open GlobalTheory GlobalTheory.ArFormMul
namespace GlobalTheory.ArFormMul
theorem _root_.solution : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) (D : ℕ) (h : IsRegVar p D) (t : ∀ σ : k →+* ℂ, CxPts p σ → ℝ) (j : ℕ) (θ : h.Fld), h.IsArForm 0 (fun σ => (h.atlas σ).fn (t σ)) → h.IsArForm j θ → h.IsArForm j ((fun σ => (h.atlas σ).fn (t σ)) * θ) := by
  intro k _ X p D h t j θ hf hθ
  have hpt : ∀ σ (x : (h.atlas σ).Pt), ((fun σ => (h.atlas σ).fn (t σ)) * θ) σ x =
      ((t σ x.pt : ℝ) : ℂ) • θ σ x := fun σ x => by
    show algebraMap ℂ _ _ * θ σ x = _
    rw [Algebra.smul_def]
  refine ⟨fun σ => ⟨GlobalTheory.CxForm.FormMul.isForm_mul _ _ _ (hf.1 σ).1 (hθ.1 σ).1, fun x => ?_⟩, ?_⟩
  · rw [hpt]
    obtain ⟨hT, hR⟩ := (hθ.1 σ).2 x
    refine ⟨fun S hS => hT S ?_, fun S => ?_⟩
    · intro h0; apply hS; rw [map_smul, Finsupp.smul_apply, h0, smul_zero]
    · rw [map_smul, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, hR S, smul_eq_mul, smul_eq_mul, map_mul,
        Complex.conj_ofReal]
  · intro σ σ' x x' e hc
    have h0 := hf.2 σ σ' x x' e hc
    have h1 := hθ.2 σ σ' x x' e hc
    rw [pow_zero, one_smul] at h0
    show GlobalTheory.CxForm.swap ((h.atlas σ').fn (t σ') x' * θ σ' x') = _ • ((h.atlas σ).fn (t σ) x * θ σ x)
    rw [map_mul, h0, h1, mul_smul_comm]
end GlobalTheory.ArFormMul
