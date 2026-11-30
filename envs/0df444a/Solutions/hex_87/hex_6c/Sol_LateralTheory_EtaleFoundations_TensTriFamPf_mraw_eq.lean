-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TensTriFamPf.mraw_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:35:15.742137+00:00
-- url     : https://prove2.me/submissions/1a960f8d-edf2-49e0-b765-3017914e7533

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_90.hex_a0.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductOfFamilyAndLeibniz
import Definitions.hex_e0.hex_f1.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductFamilyOfGluing
import Theorems.hex_87.hex_f2.Thm_LateralTheory_EtaleFoundations_TensTriFamPf_res_id
import Theorems.hex_84.hex_5c.Thm_LateralTheory_EtaleFoundations_TensTriFamPf_lift_single
import Theorems.hex_a1.hex_fb.Thm_LateralTheory_EtaleFoundations_TensTriFamPf_B_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensTriFamPf
variable {R : Type} [CommRing R]
variable {I J K T M L : Cx R}
variable (hg : SecGlue) (τ : Pair I J T) (hτ : τ.IsTensor) (μ' : Pair J K M) (ν' : Pair I M L)
namespace LateralTheory.EtaleFoundations.TensTriFamPf
theorem _root_.solution (U : Scheme.{0}) (s t u st tu w : ℤ) (h1 : s + t = st) (h2 : st + u = w) (h3 : t + u = tu)
    (h4 : s + tu = w) (a : Sec (I.X s) U) (b : Sec (J.X t) U) (c : Sec (K.X u) U) :
    mraw hg τ hτ μ' ν' U st u w h2 (τ.mul U s t st h1 a b) c = ν'.mul U s tu w h4 a (μ'.mul U t u tu h3 b c) := by
  subst h3
  have h := res_mraw_eq_of_lift hg τ hτ μ' ν' (h2 := h2) (τ.mul U s t st h1 a b) c (𝟙 U)
    (DirectSum.of _ (⟨(s, t), h1⟩ : {p : ℤ × ℤ // p.1 + p.2 = st}) (a ⊗ₜ[ULift.{1} R] b))
    (by rw [lift_single, res_id])
  rw [res_id, res_id] at h
  rw [h, B_single]
end LateralTheory.EtaleFoundations.TensTriFamPf
