-- Prove2me | solution 1 for GlobalTheory.LineQuot.desc_app_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:40:23.822482+00:00
-- url     : https://prove2.me/submissions/c1e72e81-a73b-4219-9f5a-e0a06e0ae52f

import Mathlib
import Definitions.hex_ed.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpNaturality
import Definitions.hex_5f.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRelationUniqueQuotient
import Theorems.hex_ee.hex_16.Thm_GlobalTheory_LineQuot_desc_app
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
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
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LineQuot
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineQuot
open GlobalTheory.Twist (resM app_resM sec_ext_of_cover)
attribute [local instance] Abelian.hasFiniteBiproducts
variable {T : Scheme.{0}} {L Q : T.Modules} {N : ℕ}
namespace GlobalTheory.LineQuot
theorem _root_.solution {k : Type} [CommRing k] {Q' : T.Modules} {φ : T ⟶ PSpace k N}
    {s : Fin (N + 1) → (L ⟶ Q)} {s' : Fin (N + 1) → (L ⟶ Q')} (hs : Rel φ s) (hs' : Rel φ s')
    {W : T.Opens} (i j : Fin (N + 1)) (hi : W ≤ φ ⁻¹ᵁ ProjSpace.chart k N i)
    (hj : Function.Injective ((s j).app W)) (u : Γ(⨁ fun _ : Fin (N + 1) => L, W))
    (h0 : (biproduct.desc s).app W u = 0) : (biproduct.desc s').app W u = 0 := by
  set v : Γ(L, W) := ∑ m, ProjSpace.pullRatio φ W i hi m •
    (biproduct.π (fun _ : Fin (N + 1) => L) m).app W u with hv
  have key : ∀ {Q₁ : T.Modules} (s₁ : Fin (N + 1) → (L ⟶ Q₁)), Rel φ s₁ →
      (biproduct.desc s₁).app W u = (s₁ i).app W v := by
    intro Q₁ s₁ h₁
    rw [desc_app, hv, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [h₁ i m W hi, Scheme.Modules.Hom.app_smul]
  have hv0 : v = 0 := hj (by rw [hs i j W hi, ← key s hs, h0, smul_zero, map_zero])
  rw [key s' hs', hv0, map_zero]
end GlobalTheory.LineQuot
