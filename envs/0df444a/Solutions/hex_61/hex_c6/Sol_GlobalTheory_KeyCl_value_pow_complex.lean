-- Prove2me | solution 1 for GlobalTheory.KeyCl.value_pow_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:18:26.311542+00:00
-- url     : https://prove2.me/submissions/5ce5be6d-da55-47a1-ab52-fc82a7f93803

import Mathlib
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRootOfKeyFormula
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_76.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LatticeBlocks
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_c4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusConstMul
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_e6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRulePowComplex
import Theorems.hex_50.hex_cc.Thm_GlobalTheory_KeyCl_value_of_normalAt
import Theorems.hex_02.hex_63.Thm_GlobalTheory_KeyNormalExists_exists_normalAt
import Theorems.hex_37.hex_63.Thm_GlobalTheory_KeyPow_normalAt_pow
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_13.hex_43.Thm_GlobalTheory_thetaUnifAV_all
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyCl
open GlobalTheory GlobalTheory.KeyCl
namespace GlobalTheory.KeyCl
theorem _root_.solution : ∀ κ : Rule, Homog (fun _ => 1) κ → ThetaOne κ →
    ∀ (x y : KeyIn ℂ) (j : ℕ), GlobalTheory.KeyPow.IsKeyPow y x j → κ ℂ y = κ ℂ x ^ j := by
  intro κ hH hT x y j hp
  obtain ⟨⟨τ, M, a, b, c, hab, hc, hM, hN⟩, -⟩ := KeyNormalExists.exists_normalAt GlobalTheory.thetaUnifAV_all x
  have hre : ∀ f : Fin x.P.g → ℂ, (∀ i, f i = 0 ∨ f i = 1 / 2) → (fun k => ((f k).re : ℂ)) = f := by
    intro f hf
    funext k
    rcases hf k with h | h <;> rw [h] <;> norm_num
  have ha := hre a hab.1
  have hb := hre b hab.2
  obtain ⟨e, τ', M', hdet, hN'⟩ := KeyPow.normalAt_pow x y j τ M (fun k => (a k).re) (fun k => (b k).re) c hp
    (by rw [ha, hb]; exact hN)
  have hx := value_of_normalAt hH hT x hab hc hM hN
  have hy := value_of_normalAt hH hT y
    ⟨fun p => by rw [congrFun ha (e.symm p).2]; exact hab.1 _,
      fun p => by rw [congrFun hb (e.symm p).2]; exact hab.2 _⟩
    (pow_ne_zero j hc) (by rw [hdet]; exact pow_ne_zero j hM) hN'
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, hy, hx, hdet, div_pow, ← _root_.pow_mul, ← _root_.pow_mul, ← _root_.pow_mul,
    ← _root_.pow_mul, mul_comm j 4, mul_comm j 8]
end GlobalTheory.KeyCl
