-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.abstractSymbol_mk_infiniteEmbedding_of_isReal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:39:03.591817+00:00
-- url     : https://prove2.me/submissions/928889c9-0c0d-430a-a023-d4d6a5e03a0d

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_b4.hex_58.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlaces
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
import Theorems.hex_96.hex_47.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_ideleClassNorm_eq_map
import Theorems.hex_18.hex_61.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_mk_of_natCard_le_two
import Theorems.hex_13.hex_86.Thm_GroundTheory_Global_IdeleClassLimit_ideleSymbol_infiniteEmbedding_neg_one_ne_one
import Theorems.hex_e1.hex_e7.Thm_GroundTheory_Global_IdeleClassLimit_isMulCommutative_galFixed
import Theorems.hex_4a.hex_e6.Thm_GroundTheory_Global_IdeleClassLimit_isReal_comap_fixedSubfield
import Theorems.hex_fa.hex_09.Thm_GroundTheory_Global_IdeleClassLimit_le_fixedSubfield_sup_maxCyclotomic
import Theorems.hex_a4.hex_0f.Thm_GroundTheory_Global_IdeleClassLimit_natCard_galFixed_le_two
import Theorems.hex_df.hex_53.Thm_GroundTheory_Global_apply_eq_neg_of_isConj
import Theorems.hex_b4.hex_51.Thm_GroundTheory_Global_ideleNorm_infiniteEmbedding
import Theorems.hex_b5.hex_eb.Thm_GroundTheory_Global_ideleSymbol_infiniteEmbedding
import Theorems.hex_97.hex_cf.Thm_GroundTheory_Global_isComplex_of_mul_self_eq_neg_one
import Theorems.hex_1b.hex_92.Thm_GroundTheory_Global_isConj_conjAt
import Theorems.hex_29.hex_6c.Thm_GroundTheory_Global_restrictNormal_restrictScalars_ideleSymbol
import Theorems.hex_59.hex_10.Thm_GroundTheory_Global_restrictScalarsHom_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false

section
namespace GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace FiniteSubfield
end FiniteSubfield
end
end GroundTheory.Global
end
section
namespace GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IntermediateField
  GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract ComplexConjugate NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
section FixedField
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
end FixedField
end
end GroundTheory.Global
end
section
namespace GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IntermediateField
  GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract ComplexConjugate NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace IdeleClassLimit
open FiniteSubfield
section Fixed
variable {K E : FiniteSubfield} [Fact (K ≤ E)] (τ : E.1 ≃ₐ[K.1] E.1)
end Fixed
end IdeleClassLimit
end
end GroundTheory.Global
end
section
namespace GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IntermediateField
  GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract ComplexConjugate NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace IdeleClassLimit
open FiniteSubfield
section Fixed
variable {K E : FiniteSubfield} [Fact (K ≤ E)] (τ : E.1 ≃ₐ[K.1] E.1)
end Fixed
end IdeleClassLimit
end
end GroundTheory.Global
end
section
noncomputable section
namespace GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion GroundTheory.ProfCoh
  GroundTheory.GroupCoh
open scoped NumberField.LiesOver ComplexConjugate
namespace InfinitePlace
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {v : InfinitePlace K}
  (w : InfinitePlace L) [w.LiesOver v]
section Degree
end Degree
end InfinitePlace
end GroundTheory.Global
end
end
section
noncomputable section
namespace GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion GroundTheory.ProfCoh
  GroundTheory.GroupCoh
open scoped NumberField.LiesOver ComplexConjugate
namespace InfinitePlace
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {v : InfinitePlace K}
  (w : InfinitePlace L) [w.LiesOver v]
section Degree
end Degree
end InfinitePlace
end GroundTheory.Global
end
end
section
namespace GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IntermediateField
  GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract ComplexConjugate NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace IdeleClassLimit
open FiniteSubfield
section Main
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
theorem abstractSymbol_mk_infiniteEmbedding_comap {E : FiniteSubfield} [Fact (K ≤ E)] [Fact (L ≤ E)]
    {τ : E.1 ≃ₐ[K.1] E.1} (hτ : τ * τ = 1) {i : E.1} (hi : i * i = -1) (hτi : τ i = -i)
    [(E.1.fixingSubgroup.subgroupOf (fixedSubfield τ).1.fixingSubgroup).Normal]
    {w : InfinitePlace E.1} (hτw : ComplexEmbedding.IsConj w.embedding τ)
    (x : ((w.comap (algebraMap (fixedSubfield τ).1 E.1)).comap
      (algebraMap K.1 (fixedSubfield τ).1)).Completionˣ) :
    abstractSymbol K L (IdeleClassGroup.mk K.1 (infiniteEmbedding ((w.comap
      (algebraMap (fixedSubfield τ).1 E.1)).comap (algebraMap K.1 (fixedSubfield τ).1)) x)) =
      Abelianization.of (infiniteLocalSymbol L.1 ((w.comap (algebraMap (fixedSubfield τ).1 E.1)).comap
        (algebraMap K.1 (fixedSubfield τ).1)) x) := by
  have := isMulCommutative_galFixed hτ hi hτi
  have hu := isReal_comap_fixedSubfield hτw
  have hfin : Module.finrank ((w.comap (algebraMap (fixedSubfield τ).1 E.1)).comap
      (algebraMap K.1 (fixedSubfield τ).1)).Completion
      (w.comap (algebraMap (fixedSubfield τ).1 E.1)).Completion = 1 :=
    (GroundTheory.Global.InfinitePlace.finrank_completion_eq_one_iff _).2
      fun h ↦ not_isComplex_iff_isReal.2 hu h.2
  let y : (w.comap (algebraMap (fixedSubfield τ).1 E.1)).Completionˣ :=
    Units.map (algebraMap ((w.comap (algebraMap (fixedSubfield τ).1 E.1)).comap
      (algebraMap K.1 (fixedSubfield τ).1)).Completion
      (w.comap (algebraMap (fixedSubfield τ).1 E.1)).Completion).toMonoidHom x
  have hny : LocalField.normUnits ((w.comap (algebraMap (fixedSubfield τ).1 E.1)).comap
      (algebraMap K.1 (fixedSubfield τ).1)).Completion
      (w.comap (algebraMap (fixedSubfield τ).1 E.1)).Completion y = x := by
    apply Units.ext
    rw [LocalField.coe_normUnits]
    change Algebra.norm _ (algebraMap _ _ (x : ((w.comap (algebraMap (fixedSubfield τ).1 E.1)).comap
      (algebraMap K.1 (fixedSubfield τ).1)).Completion)) = _
    rw [Algebra.norm_algebraMap, hfin, pow_one]
  have e1 : infiniteEmbedding ((w.comap (algebraMap (fixedSubfield τ).1 E.1)).comap
      (algebraMap K.1 (fixedSubfield τ).1)) x =
      ideleNorm K.1 (fixedSubfield τ).1
        (infiniteEmbedding (w.comap (algebraMap (fixedSubfield τ).1 E.1)) y) := by
    rw [ideleNorm_infiniteEmbedding, hny]
  have hsym := abstractSymbol_mk_of_natCard_le_two (fixedSubfield τ) E
    (natCard_galFixed_le_two hτ hi hτi) (le_fixedSubfield_sup_maxCyclotomic hτ hi hτi)
    (ideleSymbol_infiniteEmbedding_neg_one_ne_one hτ hi hτi hτw)
    (infiniteEmbedding (w.comap (algebraMap (fixedSubfield τ).1 E.1)) y)
  have e2 : IdeleClassGroup.mk K.1 (ideleNorm K.1 (fixedSubfield τ).1
      (infiniteEmbedding (w.comap (algebraMap (fixedSubfield τ).1 E.1)) y)) =
      FiniteSubfield.ideleClassNorm (le_fixedSubfield τ)
        (IdeleClassGroup.mk (fixedSubfield τ).1
          (infiniteEmbedding (w.comap (algebraMap (fixedSubfield τ).1 E.1)) y)) := rfl
  rw [e1, e2, abstractSymbol_ideleClassNorm_eq_map (K' := fixedSubfield τ) (L' := E), hsym,
    Abelianization.map_of, MonoidHom.comp_apply, restrictScalarsHom_apply,
    show ∀ σ : E.1 ≃ₐ[K.1] E.1, AlgEquiv.restrictNormalHom L.1 σ = σ.restrictNormal L.1 from fun _ ↦ rfl,
    restrictNormal_restrictScalars_ideleSymbol, ← e1,
    ideleSymbol_infiniteEmbedding]
end Main
end IdeleClassLimit
end
end GroundTheory.Global
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IntermediateField
  GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract ComplexConjugate NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
theorem solution (v : InfinitePlace K.1) (hv : v.IsReal)
    (x : v.Completionˣ) :
    abstractSymbol K L (IdeleClassGroup.mk K.1 (infiniteEmbedding v x)) =
      Abelianization.of (infiniteLocalSymbol L.1 v x) := by
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℚ̄) two_pos
  have : FiniteDimensional ℚ ℚ⟮I⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral I)
  let F₀ : FiniteSubfield := ⟨L.1 ⊔ ℚ⟮I⟯, inferInstance⟩
  have hF₀E : F₀ ≤ galoisClosure F₀ := le_galoisClosure F₀
  have hLE : L ≤ galoisClosure F₀ := (show L.1 ≤ L.1 ⊔ ℚ⟮I⟯ from le_sup_left).trans hF₀E
  have hIE : I ∈ (galoisClosure F₀).1 :=
    hF₀E ((show ℚ⟮I⟯ ≤ L.1 ⊔ ℚ⟮I⟯ from le_sup_right) (mem_adjoin_simple_self ℚ I))
  have : Fact (L ≤ galoisClosure F₀) := ⟨hLE⟩
  have : Fact (K ≤ galoisClosure F₀) := ⟨hKL.out.trans hLE⟩
  have hEn : (galoisClosure F₀).1.fixingSubgroup.Normal := by
    change (normalClosure ℚ F₀.1 ℚ̄).fixingSubgroup.Normal
    have : IsGalois ℚ (normalClosure ℚ F₀.1 ℚ̄) := IsGalois.normalClosure ℚ F₀.1 ℚ̄
    exact IsGalois.fixingSubgroup_normal_of_isGalois _
  have : ((galoisClosure F₀).1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal :=
    hEn.subgroupOf _
  let i : (galoisClosure F₀).1 := ⟨I, hIE⟩
  have hi : i * i = -1 := Subtype.ext (by
    change I * I = -1
    rw [← sq, hI])
  obtain ⟨w, hw'⟩ := comap_surjective (k := K.1) (K := (galoisClosure F₀).1) v
  have hw : w.comap (algebraMap K.1 (galoisClosure F₀).1) = v := hw'
  have hram : w.IsRamified K.1 :=
    isRamified_iff.2 ⟨isComplex_of_mul_self_eq_neg_one hi w, by rw [hw]; exact hv⟩
  have hτw : ComplexEmbedding.IsConj w.embedding (conjAt K.1 w) := isConj_conjAt hram
  have hτi : conjAt K.1 w i = -i := apply_eq_neg_of_isConj hτw hi
  have : ((galoisClosure F₀).1.fixingSubgroup.subgroupOf
      (fixedSubfield (conjAt K.1 w)).1.fixingSubgroup).Normal := hEn.subgroupOf _
  have hvu : (w.comap (algebraMap (fixedSubfield (conjAt K.1 w)).1 (galoisClosure F₀).1)).comap
      (algebraMap K.1 (fixedSubfield (conjAt K.1 w)).1) = v := by
    rw [← hw, ← comap_comp, ← IsScalarTower.algebraMap_eq]
  subst hvu
  exact abstractSymbol_mk_infiniteEmbedding_comap K L (conjAt_mul_self w) hi hτi hτw x
