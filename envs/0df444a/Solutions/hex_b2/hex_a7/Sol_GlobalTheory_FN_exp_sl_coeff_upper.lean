-- Prove2me | solution 1 for GlobalTheory.FN.exp_sl_coeff_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:33:02.718931+00:00
-- url     : https://prove2.me/submissions/e1ad9611-3ae2-46bd-a22e-e1edd323c5a4

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_77.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmpPropsStatement
import Definitions.hex_59.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspExpansionAtInfinityPropertiesStatement
import Definitions.hex_2e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspExpansionAtInfinityCompRatAffineStatement
import Definitions.hex_46.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusUpperHalfPlanePropertiesStatement
import Definitions.hex_f8.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpTwoPiIRatInFieldRootsOfUnityPropertiesStatement
import Definitions.hex_fb.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionFieldExtClosureInjectiveStatement
import Definitions.hex_e8.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHahnSeriesScaleTwistRingHomStatement
import Definitions.hex_36.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldExpUpperTriangular
import Theorems.hex_17.hex_fa.Thm_GlobalTheory_T_cmp_mul_ofSL_and_up_cmp_eq_up_mob
import Theorems.hex_62.hex_94.Thm_GlobalTheory_T_exists_hahnSeries_scale_twist_ringHom
import Theorems.hex_57.hex_85.Thm_GlobalTheory_T_expTwoPiIRatInField_roots_of_unity_properties
import Theorems.hex_4f.hex_fd.Thm_GlobalTheory_T_fractionField_ext_closure_injective
import Theorems.hex_6a.hex_e7.Thm_GlobalTheory_T_glTwoPosRatMobius_upperHalfPlane_properties
import Theorems.hex_5e.hex_c0.Thm_GlobalTheory_T_isCuspExpansionAtInfinity_comp_rat_affine
import Theorems.hex_f2.hex_4e.Thm_GlobalTheory_T_isCuspExpansionAtInfinity_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.FN
namespace GlobalTheory.FN
theorem _root_.solution (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ)
    (T : Frac Ω ε) (g : GQ) (hg : ent g 1 0 = 0) (f : T.K) (r : ℚ) :
    (T.exp (T.sl g f)).coeff (r * ent g 0 0 / ent g 1 1) =
      eOm ε (r * ent g 0 1 / ent g 1 1) * (T.exp f).coeff r := by
  obtain ⟨hl, hmob⟩ := (GlobalTheory.T.glTwoPosRatMobius_upperHalfPlane_properties).2.2.2.2.2 g hg
  obtain ⟨_, hε, h0, hadd, _, _⟩ := GlobalTheory.T.expTwoPiIRatInField_roots_of_unity_properties Ω ε
  obtain ⟨Φ, hΦ⟩ := GlobalTheory.T.exists_hahnSeries_scale_twist_ringHom Ω Ω (RingHom.id Ω) (ent g 0 0 / ent g 1 1)
    (fun r => eOm ε (r * (ent g 0 1 / ent g 1 1))) hl (by simpa using h0)
    (fun r r' => by simp only [add_mul, hadd])
  have key : (T.exp.toRingHom.comp (T.sl g).toRingEquiv.toRingHom) = Φ.comp T.exp.toRingHom := by
    apply (GlobalTheory.T.fractionField_ext_closure_injective Ω ε T).1
    intro a
    obtain ⟨a', ha', hsl⟩ := (GlobalTheory.T.fractionField_ext_closure_injective Ω ε T).2.1 g a
    have hE : IsExp ε a' (Φ (T.exp (T.io a))) := by
      refine GlobalTheory.T.isCuspExpansionAtInfinity_comp_rat_affine Ω ε a a' (ent g 0 0 / ent g 1 1) (ent g 0 1 / ent g 1 1) _ _ hl
        (fun z hz => ?_) (fun s => ?_) (T.exp_io a)
      · rw [ha', (GlobalTheory.T.cmp_mul_ofSL_and_up_cmp_eq_up_mob).2.2.2 g a z hz, hmob z]
      · rw [hΦ, map_mul, hε]
        rfl
    have hu := (GlobalTheory.T.isCuspExpansionAtInfinity_properties Ω ε).2.1 _ _ _ (T.exp_io a') hE
    show T.exp (T.sl g (T.io a)) = Φ (T.exp (T.io a))
    rw [hsl, hu]
  have hc := congrArg (fun h : HahnSeries ℚ Ω => h.coeff (r * (ent g 0 0 / ent g 1 1)))
    (RingHom.congr_fun key f)
  simp only [RingHom.comp_apply] at hc
  rw [mul_div_assoc, mul_div_assoc]
  refine (show (T.exp (T.sl g f)).coeff (r * (ent g 0 0 / ent g 1 1)) = _ from hc).trans ?_
  rw [hΦ]
  rfl
end GlobalTheory.FN
