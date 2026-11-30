-- Prove2me | solution 1 for UpperTheory.MayerVietorisKummerChernClass.isC_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T23:17:21.579234+00:00
-- url     : https://prove2.me/submissions/8dfa8bd4-19d8-44c7-8b12-825a70304c08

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
import Theorems.hex_71.hex_9c.Thm_UpperTheory_MayerVietorisKummerChernClass_sub_res
import Theorems.hex_ef.hex_97.Thm_UpperTheory_MayerVietorisKummerChernClass_sep_root
import Theorems.hex_1c.hex_43.Thm_UpperTheory_MayerVietorisKummerChernClass_sep_root2
import Theorems.hex_38.hex_39.Thm_UpperTheory_MayerVietorisKummerChernClass_ev_res
import Theorems.hex_74.hex_51.Thm_UpperTheory_MayerVietorisKummerChernClass_ev_ext
import Theorems.hex_07.hex_d1.Thm_GlobalTheory_EtC_CupSpec_ev_ext
import Theorems.hex_7a.hex_d8.Thm_GlobalTheory_EtC_CupSpec_ev_res
import Theorems.hex_42.hex_f8.Thm_GlobalTheory_T_chosenInjectiveResolutionEtaleSheaf_sections_exactness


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
namespace UpperTheory.MayerVietorisKummerChernClass
theorem _root_.solution {q : ℕ} [NeZero q] {E : Spc} (hE : Inv q E) {ℓ : ∀ U : Scheme.{0}, Sx E 1 U → (Γ(U, ⊤))ˣ}
    (hℓ : ∀ {V U : Scheme.{0}} (g : V ⟶ U) (x : Sx E 1 U), ℓ V (x.res g) = um g (ℓ U x))
    {γ γ' : Cochain ((chains (ZMod q)).obj E) (res _ (tw q 1)) 2} (h : IsC q ℓ γ) (h' : IsC q ℓ γ') : γ = γ' := by
  refine ev_ext _ _ fun p s hs U x => ?_
  rcases p with _ | _ | _ | p
  · obtain rfl : s = 2 := by omega
    exact (h.1 U x).trans (h'.1 U x).symm
  · obtain rfl : s = 1 := by omega
    have hq := hE U ⟨x.face 0⟩
    refine sep_root q hq (ℓ U x) _ _ fun V g v hv => ?_
    rw [ev_res, ev_res]
    have hv' : v ^ q = ℓ V (x.res g) := hv.trans (hℓ g x).symm
    exact (h.2.1 V _ v hv').trans (h'.2.1 V _ v hv').symm
  · obtain rfl : s = 0 := by omega
    have hq := hE U ⟨(x.face 0).face 0⟩
    refine sep_root2 q hq (ℓ U (x.sub 0 1 (by omega))) (ℓ U (x.sub 1 1 (by omega))) _ _ fun V g v v' hv hv' => ?_
    rw [ev_res, ev_res]
    have e1 : v ^ q = ℓ V ((x.res g).sub 0 1 (by omega)) := by rw [sub_res, hℓ]; exact hv
    have e2 : v' ^ q = ℓ V ((x.res g).sub 1 1 (by omega)) := by rw [sub_res, hℓ]; exact hv'
    exact (h.2.2 V _ v v' e1 e2).trans (h'.2.2 V _ v v' e1 e2).symm
  · have : Subsingleton (Sec ((res _ (tw q 1)).X s) U) := (GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_sections_exactness _ (tw q 1) U).2.2.2 s (by omega)
    exact Subsingleton.elim _ _
end UpperTheory.MayerVietorisKummerChernClass
