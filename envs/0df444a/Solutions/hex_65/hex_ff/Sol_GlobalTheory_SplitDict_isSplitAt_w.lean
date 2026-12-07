-- Prove2me | solution 1 for GlobalTheory.SplitDict.isSplitAt_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:33:35.642903+00:00
-- url     : https://prove2.me/submissions/6399e7bf-554b-4d4c-846a-420decbdb37a

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_63.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceLocalComponentExistsUniqueClassStatement
import Definitions.hex_bf.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DefiniteUnitaryAutFormEqZeroOfFinitePointsStatement
import Definitions.hex_2c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLocUniqueOfIsSplitAt
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomTrivOutsideLoc
import Definitions.hex_1a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfSupportedAtSplit
import Definitions.hex_21.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalComponentsAgreeSplitPlaceDictionary
import Theorems.hex_1a.hex_3f.Thm_GlobalTheory_SplitDict_under_w
import Theorems.hex_38.hex_18.Thm_GlobalTheory_SplitDict_kappa_eq_zero
import Theorems.hex_b4.hex_63.Thm_GlobalTheory_SplitDict_kappa_split
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ee.hex_0b.Thm_GlobalTheory_SplitLift_compAt_Em
import Theorems.hex_ed.hex_24.Thm_GlobalTheory_SplitLift_conj_Em
import Theorems.hex_51.hex_d5.Thm_GlobalTheory_SplitLift_proj_Em
import Theorems.hex_a0.hex_55.Thm_GlobalTheory_SplitLift_proj_Ep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.SplitDict
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => maximalRealSubfield L
namespace GlobalTheory.SplitDict
theorem _root_.solution (F : FinIso L n) (s : SplitPlace L) (i : s.v.adicCompletion L⁺ ≃+* s.w.adicCompletion L)
    (hic : Continuous i) (hi : ∀ x : L, i (s.i x) = algebraMap L (s.w.adicCompletion L) x) : IsSplitAt s.w := by
  by_contra hns
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp (IsCMField.complexConj_ne_one L)
  set δ : L := y - IsCMField.complexConj L y with hδdef
  have hδ : IsCMField.complexConj L δ = -δ := by
    rw [hδdef, map_sub, IsCMField.complexConj_apply_apply]; ring
  have hδ0 : δ ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
  have hfix : IsCMField.complexConj L (δ * δ) = δ * δ := by rw [map_mul, hδ]; ring
  let d : L⁺ := ⟨δ * δ, (IsCMField.complexConj_eq_self_iff L _).1 hfix⟩
  have hd : δ * δ = algebraMap L⁺ L d := rfl
  have hr : s.i δ ≠ 0 := (map_ne_zero _).2 hδ0
  have hk : F.κ (GlobalTheory.SplitLift.Em s δ) = 0 := by
    ext1 u
    change F.κ (GlobalTheory.SplitLift.Em s δ) u = 0
    by_cases hu : u = s.w
    · subst hu
      rw [kappa_split F s i hic hi, GlobalTheory.SplitLift.proj_Em s δ d hd hr, map_zero]
    · apply kappa_eq_zero
      apply GlobalTheory.SplitLift.compAt_Em
      rw [← under_w s]
      exact fun h => hns ⟨u, hu, h⟩
  have h0 : GlobalTheory.SplitLift.Em s δ = 0 := F.κ.injective (hk.trans (map_zero _).symm)
  have h1 := GlobalTheory.SplitLift.proj_Ep s δ d hd hr
  rw [← GlobalTheory.SplitLift.conj_Em s δ hδ, h0, map_zero, map_zero] at h1
  exact zero_ne_one h1
end GlobalTheory.SplitDict
