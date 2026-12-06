-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.abstractSymbol_mk_finiteEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:55:47.285278+00:00
-- url     : https://prove2.me/submissions/79ad5b27-2d78-4a4d-81ec-3a4fd83d32c6

import Mathlib
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_fb.hex_87.Def_GroundTheory_GlobalFields_GlobalReciprocity_DegreeLift
import Definitions.hex_49.hex_ce.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PowInvariant
import Definitions.hex_5d.hex_1b.Def_GroundTheory_GlobalFields_GlobalReciprocity_FinitePlaces
import Theorems.hex_d7.hex_52.Thm_GroundTheory_Global_IdeleClassLimit_exists_abstractSymbol_eq_localSymbol
import Theorems.hex_08.hex_ac.Thm_GroundTheory_Global_Cyclotomic_exists_mem_stabilizer_toPadicInt_ne_zero
import Theorems.hex_ef.hex_f1.Thm_GroundTheory_Global_FiniteSubfield_exists_liesOver_prime
import Theorems.hex_65.hex_9d.Thm_GroundTheory_Global_FiniteSubfield_exists_mem_stabilizer_restrictHom_eq
import Theorems.hex_d9.hex_04.Thm_GroundTheory_Global_FiniteSubfield_exists_placeBelow_eq
import Theorems.hex_68.hex_75.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_ideleClassNorm_eq_one
import Theorems.hex_a2.hex_b7.Thm_GroundTheory_Global_ker_localSymbol
import Theorems.hex_2d.hex_c3.Thm_GroundTheory_Global_localSymbol_mem_stabilizer
import Theorems.hex_e0.hex_80.Thm_GroundTheory_Global_mk_finiteEmbedding_normUnits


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
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup SemiLocal
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [hN : (L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
  [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K.1))
    (x : (v.adicCompletion K.1)ˣ) :
    abstractSymbol K L (IdeleClassGroup.mk K.1 (finiteEmbedding v x)) =
      Abelianization.of (localSymbol L.1 v x) := by
  obtain ⟨P, hPp, hP, rfl⟩ := exists_placeBelow_eq K v
  set σ := localSymbol L.1 (FiniteSubfield.placeBelow P hP K) x with hσdef

  let wL : PlacesOver L.1 (FiniteSubfield.placeBelow P hP K) :=
    ⟨FiniteSubfield.placeBelow P hP L, inferInstance⟩
  have hσw : σ ∈ MulAction.stabilizer (L.1 ≃ₐ[K.1] L.1) (FiniteSubfield.placeBelow P hP L).asIdeal :=
    localSymbol_mem_stabilizer L.1 _ wL x

  obtain ⟨τ, hτ⟩ := restrictHom_surjective (F := K) (E := L) σ
  obtain ⟨σ₀, hσ₀P, hσ₀⟩ := exists_mem_stabilizer_restrictHom_eq hP τ (by rw [hτ]; exact hσw)
  obtain ⟨p, hp, hpP⟩ := exists_liesOver_prime P hP
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h, hhP, hhL, hh⟩ := exists_mem_stabilizer_toPadicInt_ne_zero P p L (σ₀ : Gal(ℚ̄/ℚ))
  have hhK : h ∈ K.1.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (show K.1 ≤ L.1 from hKL.out) hhL
  have hsK : (σ₀ : Gal(ℚ̄/ℚ)) * h ∈ K.1.fixingSubgroup := mul_mem σ₀.2 hhK
  have hsσ : restrictHom (E := L) (⟨(σ₀ : Gal(ℚ̄/ℚ)) * h, hsK⟩ : K.1.fixingSubgroup) = σ := by
    have h1 : restrictHom (E := L) (⟨h, hhK⟩ : K.1.fixingSubgroup) = 1 := by
      rw [← MonoidHom.mem_ker, ker_restrictHom]
      exact Subgroup.mem_subgroupOf.2 hhL
    rw [show (⟨(σ₀ : Gal(ℚ̄/ℚ)) * h, hsK⟩ : K.1.fixingSubgroup) = σ₀ * ⟨h, hhK⟩ from rfl, map_mul,
      h1, mul_one, hσ₀, hτ]
  obtain ⟨y, hy1, hy2⟩ := exists_abstractSymbol_eq_localSymbol K L P hP _ hsK (mul_mem hσ₀P hhP) hh
  rw [hsσ] at hy1 hy2

  have he : x * y⁻¹ ∈ (localSymbol L.1 (FiniteSubfield.placeBelow P hP K)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hy2, hσdef, mul_inv_cancel]
  rw [ker_localSymbol L.1 _ wL] at he
  obtain ⟨z, hz⟩ := he
  have hx : x = y * LocalField.normUnits ((FiniteSubfield.placeBelow P hP K).adicCompletion K.1)
      (wL.1.adicCompletion L.1) z := by
    rw [hz, mul_left_comm, mul_inv_cancel, mul_one]
  have h2 : abstractSymbol K L (IdeleClassGroup.mk K.1 (finiteEmbedding
      (FiniteSubfield.placeBelow P hP K) (LocalField.normUnits
        ((FiniteSubfield.placeBelow P hP K).adicCompletion K.1) (wL.1.adicCompletion L.1) z))) = 1 := by
    rw [mk_finiteEmbedding_normUnits (K := K.1) (L := L.1) (FiniteSubfield.placeBelow P hP K) wL z]
    exact abstractSymbol_ideleClassNorm_eq_one K L _
  rw [hx, map_mul, map_mul, map_mul, hy1, h2, mul_one]
end GroundTheory.Global.IdeleClassLimit
