-- Prove2me | solution 1 for UpperTheory.MayerVietorisKummerChernClass.pull_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T23:18:55.309972+00:00
-- url     : https://prove2.me/submissions/09734511-e739-44cb-9750-63de8a06d887

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_21.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLiftStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddiStatement
import Definitions.hex_64.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSequenceEtaleTateTwistStatement
import Definitions.hex_41.hex_e7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_KummerCocycleMayerVietorisOfCover
import Theorems.hex_11.hex_a9.Thm_UpperTheory_MayerVietorisKummerChernClass_lineUnit_pr
import Theorems.hex_43.hex_ee.Thm_UpperTheory_MayerVietorisKummerChernClass_lineUnit_res
import Theorems.hex_83.hex_c3.Thm_UpperTheory_MayerVietorisKummerChernClass_res_map
import Theorems.hex_fb.hex_23.Thm_UpperTheory_MayerVietorisKummerChernClass_isC_pull
import Theorems.hex_64.hex_40.Thm_UpperTheory_MayerVietorisKummerChernClass_isC_unique
import Theorems.hex_63.hex_ee.Thm_UpperTheory_MayerVietorisKummerChernClass_vert_one
import Theorems.hex_41.hex_6f.Thm_UpperTheory_MayerVietorisKummerChernClass_vert_zero
import Theorems.hex_17.hex_45.Thm_GlobalTheory_EtC_ClsSpec_lineUnit_res
import Theorems.hex_9c.hex_8e.Thm_GlobalTheory_EtC_ClsSpec_res_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.MayerVietorisKummerChernClass
variable {q : ℕ} [NeZero q]
namespace UpperTheory.MayerVietorisKummerChernClass
theorem _root_.solution {A X : Spc} (f : A ⟶ X) (L : X ⟶ ofCat (glCat 1)) (w : ∀ T : Scheme.{0}, Sx A 0 T → (Γ(T, ⊤))ˣ)
    (hX : Inv q X) (h : IsTrivBy (f ≫ L) w)
    (Z : Cocycle ((chains (ZMod q)).obj (EG q)) (res _ (tw q 1)) 2) (hZ : IsC q (fun _ x => lineUnit (pr q) x) Z.1)
    (ζ : Cocycle ((chains (ZMod q)).obj X) (res _ (tw q 1)) 2) (hζ : IsC q (fun _ x => lineUnit L x) ζ.1) :
    (Cochain.ofHom ((chains (ZMod q)).map f)).comp ζ.1 (zero_add 2) =
      (Cochain.ofHom ((chains (ZMod q)).map (Wmap w (inv_map f hX) h.1))).comp Z.1 (zero_add 2) := by
  have hA := inv_map (q := q) f hX
  have e : (fun (U : Scheme.{0}) (x : Sx A 1 U) => lineUnit (pr q) (x.map (Wmap w hA h.1))) =
      fun (U : Scheme.{0}) (x : Sx A 1 U) => lineUnit L (x.map f) := by
    funext U x
    have a0 : (x.map (Wmap w hA h.1)).1 0 = w U (x.face 1) := congrArg (w U) (vert_one x)
    have a1 : (x.map (Wmap w hA h.1)).1 1 = w U (x.face 0) := congrArg (w U) (vert_zero x)
    have t : lineUnit L (x.map f) * w U (x.face 0) = w U (x.face 1) := h.2 U x
    rw [lineUnit_pr, a0, a1, ← t, mul_div_cancel_right]
  have c2 : IsC q (fun (U : Scheme.{0}) (x : Sx A 1 U) => lineUnit (pr q) (x.map (Wmap w hA h.1))) _ :=
    isC_pull (Wmap w hA h.1) hZ
  rw [e] at c2
  refine isC_unique hA (ℓ := fun U x => lineUnit L (x.map f)) (fun g x => ?_) (isC_pull f hζ) c2
  rw [← lineUnit_res, res_map]
end UpperTheory.MayerVietorisKummerChernClass
