-- Prove2me | solution 1 for GroundTheory.LocalField.exists_twistFrob_fixed_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:25:55.505321+00:00
-- url     : https://prove2.me/submissions/0744f85c-c083-461e-913a-afb1c7b46a4d

import Mathlib
import Definitions.hex_b0.hex_6f.Def_GroundTheory_LocalFields_LubinTateReciprocity_RootEval
import Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
import Theorems.hex_53.hex_6d.Thm_GroundTheory_LocalField_ltSeries_one
import Theorems.hex_38.hex_da.Thm_GroundTheory_LocalField_twistFrob_rootEval
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_cd.hex_b8.Thm_GroundTheory_LocalField_FormalGroup_exists_iso_lubinTateFormalGroup
import Theorems.hex_11.hex_bb.Thm_GroundTheory_LocalField_rootEval_subst_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]} (hπ : Irreducible π)
  {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra 𝒪[K] B]
  [IsAdicComplete (maximalIdeal B) B] [IsAlgClosed (ResidueField B)]
  (hunr : (maximalIdeal 𝒪[K]).map (algebraMap 𝒪[K] B) = maximalIdeal B) (m : ℕ)
  (φ : B →ₐ[𝒪[K]] B) (hφ : ∀ x : B, residue B (φ x) = residue B x ^ Nat.card 𝓀[K])
  (u : 𝒪[K]ˣ)
include hφ
namespace GroundTheory.LocalField
theorem _root_.solution :
    ∃ x : AdjoinRoot (ltEisB π B m), twistFrob hπ hunr m φ u x = x ∧
      Polynomial.aeval x (ltEisB ((u : 𝒪[K]) * π) B m) = 0 := by
  have hπ' : Irreducible ((u : 𝒪[K]) * π) := (irreducible_units_mul u).2 hπ
  obtain ⟨θ, hθ1, -, hθφ, hθcomm, -⟩ := exists_iso_lubinTateFormalGroup hunr φ hφ hπ u
    (isLubinTateSeries_ltPoly π) (isLubinTateSeries_ltPoly ((u : 𝒪[K]) * π))
  set t := θ.hom.toPowerSeries with ht
  have ht0 : constantCoeff t = 0 := θ.hom.constantCoeff_eq_zero
  have hmap : PowerSeries.map (φ : B →+* B) t = subst (ltSeries hπ B (u : 𝒪[K])) t := hθφ
  have hcomm : ∀ a : 𝒪[K], (subst (ltSeries hπ B a) t : B⟦X⟧) = subst t (ltSeries hπ' B a) :=
    fun a => congrArg Hom.toPowerSeries (hθcomm a)
  have hs : ∀ a : 𝒪[K], HasSubst (ltSeries hπ B a) := fun a =>
    HasSubst.of_constantCoeff_zero' (constantCoeff_ltSeries hπ a)
  have hsub0 : ∀ a : 𝒪[K], constantCoeff (subst (ltSeries hπ B a) t : B⟦X⟧) = 0 := fun a => by
    rw [constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_ltSeries hπ a), ht0]

  have hval : ∀ k : ℕ, Polynomial.aeval (rootEval (isDistinguishedAt_ltEisB hπ hunr m) t)
      ((ltPolyIter ((u : 𝒪[K]) * π) k).map (algebraMap 𝒪[K] B)) =
      rootEval (isDistinguishedAt_ltEisB hπ hunr m)
        (subst (ltSeries hπ B (π ^ k)) (subst (ltSeries hπ B ((u : 𝒪[K]) ^ k)) t)) := by
    intro k
    rw [← rootEval_subst_coe _ ht0, ← ltSeries_uniformizer_pow hπ', ← hcomm, mul_pow,
      ← subst_ltSeries, subst_comp_subst_apply (hs _) (hs _)]
  refine ⟨rootEval (isDistinguishedAt_ltEisB hπ hunr m) t, ?_, ?_⟩
  · rw [twistFrob_rootEval, hmap, subst_comp_subst_apply (hs _) (hs _), subst_ltSeries,
      Units.mul_inv, ltSeries_one, X_subst]
  · have h1 := hval (m + 1)
    rw [rootEval_subst_ltSeries_uniformizer_pow_succ hπ hunr m (hsub0 _), ltPolyIter_succ_eq_mul,
      Polynomial.map_mul, map_mul, hval m] at h1
    refine eq_zero_of_rootEval_subst_mul hπ hunr m (hsub0 _) ?_ h1
    rw [coeff_one_subst ht0 (constantCoeff_ltSeries hπ _), coeff_one_ltSeries]
    exact hθ1.mul ((u.isUnit.pow m).map _)
end GroundTheory.LocalField
