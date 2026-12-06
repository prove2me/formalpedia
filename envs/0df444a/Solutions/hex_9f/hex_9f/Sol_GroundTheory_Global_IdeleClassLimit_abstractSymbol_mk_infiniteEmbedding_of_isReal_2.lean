-- Prove2me | solution 2 for GroundTheory.Global.IdeleClassLimit.abstractSymbol_mk_infiniteEmbedding_of_isReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:51:34.320215+00:00
-- url     : https://prove2.me/submissions/1e9238c0-2012-4847-abe7-b9fcd641fb13

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_b4.hex_58.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlaces
import Theorems.hex_97.hex_cf.Thm_GroundTheory_Global_isComplex_of_mul_self_eq_neg_one
import Theorems.hex_df.hex_53.Thm_GroundTheory_Global_apply_eq_neg_of_isConj
import Theorems.hex_cb.hex_15.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_mk_infiniteEmbedding_comap
import Theorems.hex_1b.hex_92.Thm_GroundTheory_Global_isConj_conjAt
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution (v : InfinitePlace K.1) (hv : v.IsReal)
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
end GroundTheory.Global.IdeleClassLimit
