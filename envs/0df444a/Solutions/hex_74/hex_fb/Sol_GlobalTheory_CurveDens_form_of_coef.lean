-- Prove2me | solution 1 for GlobalTheory.CurveDens.form_of_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:13:31.924582+00:00
-- url     : https://prove2.me/submissions/be8f3a5f-d346-4173-b280-bb67809a07a0

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_8b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricRestrictionVanishingLocus
import Theorems.hex_23.hex_da.Thm_GlobalTheory_HermFrame_conj_form
import Theorems.hex_a2.hex_07.Thm_GlobalTheory_HermFrame_form_add_left
import Theorems.hex_a3.hex_29.Thm_GlobalTheory_HermFrame_form_smul_left
import Theorems.hex_18.hex_41.Thm_GlobalTheory_Met_conj_form
import Theorems.hex_c2.hex_e2.Thm_GlobalTheory_Met_form_add_left
import Theorems.hex_e4.hex_a3.Thm_GlobalTheory_Met_form_smul_left
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurveDens
variable {X Z : Scheme.{0}}
variable {V L Q L' : X.Modules} {l : L ⟶ V} {m : V ⟶ Q} {w : l ≫ m = 0} {l' : L' ⟶ V}
variable {k : Type} [CommRing k] {p : X ⟶ Sp k} {σ : k →+* ℂ}
namespace GlobalTheory.CurveDens
theorem _root_.solution {r : ℕ} (h : Met p σ V r) {U : X.Opens} {x : CxPts p σ} {α β : Γ(X, U)} {A B v : Γ(V, U)}
    (e : v = α • A + β • B) (hβ : ev p σ U β x = 0) :
    h.form v v x = ((‖ev p σ U α x‖ ^ 2 : ℝ) : ℂ) * h.form A A x := by
  have e₁ : h.form v A x = ev p σ U α x * h.form A A x := by
    rw [e, h.form_add_left, h.form_smul_left, h.form_smul_left, hβ, zero_mul, add_zero]
  have e₂ : h.form A v x = starRingEnd ℂ (ev p σ U α x) * h.form A A x := by
    rw [← h.conj_form, e₁, map_mul, h.conj_form]
  calc h.form v v x = h.form (α • A + β • B) v x := by rw [← e]
    _ = ev p σ U α x * h.form A v x + ev p σ U β x * h.form B v x := by
      rw [h.form_add_left, h.form_smul_left, h.form_smul_left]
    _ = _ := by
      rw [hβ, zero_mul, add_zero, e₂, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
end GlobalTheory.CurveDens
