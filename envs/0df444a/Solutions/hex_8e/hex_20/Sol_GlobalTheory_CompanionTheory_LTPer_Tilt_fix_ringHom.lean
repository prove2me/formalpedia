-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.Tilt.fix_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:38:50.716853+00:00
-- url     : https://prove2.me/submissions/6c5b7119-0215-477e-999c-b54aa78b4528

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Definitions.hex_46.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalEmbeddingRangeEqField
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniformizerGaloisAction
import Definitions.hex_92.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSubLeOfNear
import Definitions.hex_c8.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPropertiesResidue
import Definitions.hex_a1.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerResidueFieldFinitePowerStatement
import Definitions.hex_bc.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSequenceNormBoundsStatement
import Definitions.hex_09.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerCompatibleSequenceApproximationStatement
import Definitions.hex_51.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerFixedPointApproximationStatement
import Definitions.hex_aa.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerDividesFrobeniusDifferenceStatement
import Definitions.hex_8d.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerCharacterEqResidueLiftStatement
import Definitions.hex_54.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerResidueCongruenceStatement
import Definitions.hex_3e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteFieldEmbeddingsDifferFrobeniusStatement
import Definitions.hex_67.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGaloisExtensionOfEmbeddingStatement
import Definitions.hex_d4.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateTeichmullerSequenceCompatibilityStatement
import Definitions.hex_8e.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobPowRead
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3a.hex_ab.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_fixed_unique
import Theorems.hex_35.hex_c3.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_near_add
import Theorems.hex_1a.hex_eb.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_near_mul
import Theorems.hex_ae.hex_20.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_norm_oc_le_one
import Theorems.hex_00.hex_bd.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_norm_sub_le_of_near
import Theorems.hex_3d.hex_22.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_sh_one
import Theorems.hex_0a.hex_2d.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_sh_zero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_7a.hex_64.Thm_GlobalTheory_T_teichmuller_fixed_point_approximation
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.LTPer.Tilt.sh_one
attribute [local simp] GlobalTheory.CompanionTheory.LTPer.Tilt.sh_zero



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory.CompanionTheory.LTPer.Tilt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.Tilt
namespace GlobalTheory.CompanionTheory.LTPer.Tilt
theorem _root_.solution {l : ℕ} [Fact l.Prime] (K : FinExt l) (π : ↥(OL K)) (f : ℕ) (hf : 0 < f)
    (hl : ‖(l : ℂ_[l])‖ ≤ ‖oc K π‖) (h1 : ‖oc K π‖ < 1)
    (hfer : ∀ c : ↥(OL K), ‖oc K c ^ l ^ f - oc K c‖ ≤ ‖oc K π‖) :
    ∃ r₀ : ↥(OL K) →+* Tl l, (∀ c, r₀ c ^ l ^ f = r₀ c) ∧ ∀ c, ‖sh (r₀ c) - oc K c‖ ≤ ‖oc K π‖ := by
  have hex : ∀ c : ↥(OL K), ∃ y : Tl l, y ^ l ^ f = y ∧ ‖sh y - oc K c‖ ≤ ‖oc K π‖ := fun c =>
    GlobalTheory.T.teichmuller_fixed_point_approximation f _ hf hl h1 (oc K c) (norm_oc_le_one K c) (hfer c)
  choose F hF1 hF2 using hex
  have huniq : ∀ (x : Tl l) (A : ↥(OL K)), x ^ l ^ f = x → ‖sh x - oc K A‖ ≤ ‖oc K π‖ → F A = x := by
    intro x A hx hA
    apply fixed_unique hf (hF1 A) hx
    refine lt_of_le_of_lt (norm_sub_le_of_near hl ?_) h1
    have e : sh (F A) - sh x = (sh (F A) - oc K A) - (sh x - oc K A) := by ring
    rw [e]
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hF2 A) (by rw [norm_neg]; exact hA))
  refine ⟨{ toFun := F, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hF1, hF2⟩
  · exact huniq 1 1 (one_pow _) (by rw [map_one, sh_one, sub_self, norm_zero]; exact norm_nonneg _)
  · intro a b
    refine huniq _ _ (by rw [mul_pow, hF1, hF1]) ?_
    rw [map_mul]
    exact near_mul (norm_oc_le_one K b) (hF2 a) (hF2 b)
  · exact huniq 0 0 (zero_pow (pow_ne_zero _ (Fact.out : l.Prime).ne_zero))
      (by rw [map_zero, sh_zero, sub_self, norm_zero]; exact norm_nonneg _)
  · intro a b
    refine huniq _ _ (by rw [add_pow_char_pow, hF1, hF1]) ?_
    rw [map_add]
    exact near_add hl (hF2 a) (hF2 b)
end GlobalTheory.CompanionTheory.LTPer.Tilt
