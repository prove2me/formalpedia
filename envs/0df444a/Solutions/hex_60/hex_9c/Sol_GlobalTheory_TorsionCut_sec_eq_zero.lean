-- Prove2me | solution 1 for GlobalTheory.TorsionCut.sec_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:13:33.636647+00:00
-- url     : https://prove2.me/submissions/521e2b30-3157-4952-8dd6-e22525bfb691

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_f8.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomogeneousComponentMulMemSpanDegree
import Definitions.hex_dd.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinrankMapAddFinrankInfKerOfFinite
import Definitions.hex_d3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformRegularityBound
import Definitions.hex_29.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPolynomialFinrankHomogeneousSubmodule
import Definitions.hex_94.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomogeneousIdealSectionsOfLineBundlePower
import Definitions.hex_52.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HilbertFunctionVanishingIdealVeryAmpleSystem
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Definitions.hex_7e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardZerosOnTorsionLeOfSymmetricVeryAmple
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianVarietyCutOutBoundedDegreeTorsion
import Theorems.hex_a0.hex_41.Thm_GlobalTheory_TorsionCut_vamp_pull
import Theorems.hex_51.hex_66.Thm_GlobalTheory_TorsionCut_isDominant_one
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_ec.hex_9c.Thm_GlobalTheory_SecDim_lbPow_mul_and_pull_and_sectionsFiniteDim_iso_invariant
import Theorems.hex_d6.hex_48.Thm_GlobalTheory_basicOpen_le_nonzeroLocus
import Theorems.hex_d5.hex_0e.Thm_GlobalTheory_card_zeros_on_torsion_le_of_symmetric_veryAmple
import Theorems.hex_a5.hex_2f.Thm_GlobalTheory_nonzeroLocus_secPowPull
import Theorems.hex_9d.hex_28.Thm_GlobalTheory_polAV_isIntegral_of_isAlgClosed
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZV
open GlobalTheory GlobalTheory.TorsionCut
namespace GlobalTheory.TorsionCut
theorem _root_.solution (h : Out.Laws) (h₂ : Out.Laws2) {K : Type} [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K))
    {Y : Scheme.{0}} (e : Y ≅ P.A.left) (M : LB Y) {σ : Type} [Finite σ] (th : σ → M.Sec) {C d k δ : ℕ}
    (hM : M.IsLB) (hs : SymB (A := P.A) (M.pull e.inv)) (hv : VAmp (e.hom ≫ P.A.hom) M th) (hδ : δ ≤ C ^ P.g)
    (h0 : ∀ n ≥ 1, SectionsHaveFiniteDimension (e.hom ≫ P.A.hom) (lbPow M n) (δ * n ^ P.g)) (hk : C ^ P.g * P.g.factorial * d < k)
    (hK : (k : K) ≠ 0) (τ : (lbPow M d).Sec)
    (hτ : ∀ x : Out.baseOver (Sp K) ⟶ P.A, x ^ k = 1 → ¬ ⊤ ≤ (x.left ≫ e.inv) ⁻¹ᵁ Out.nonzeroLocus τ) (j) :
    τ.f j = 0 := by
  have := polAV_isIntegral_of_isAlgClosed K P
  have : IsReduced Y := isReduced_of_isOpenImmersion e.hom
  by_contra hne
  obtain ⟨z, hz⟩ : ∃ z : P.A.left, z ∈ e.inv ⁻¹ᵁ Out.nonzeroLocus τ := by
    have hb : (Y.basicOpen (τ.f j) : Set Y).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      exact fun h => hne ((basicOpen_eq_bot_iff _).1 (TopologicalSpace.Opens.ext h))
    obtain ⟨y, hy⟩ := hb
    obtain ⟨z, rfl⟩ := e.inv.homeomorph.surjective y
    exact ⟨z, basicOpen_le_nonzeroLocus τ j hy⟩
  rcases Nat.eq_zero_or_pos P.g with hg | hg
  · obtain ⟨y, hy⟩ := (isDominant_one P hg).denseRange.exists_mem_open (TopologicalSpace.Opens.isOpen _) ⟨z, hz⟩
    refine hτ 1 (one_pow _) fun y' _ => ?_
    have : y' = y := Subsingleton.elim (α := PrimeSpectrum K) _ _
    subst this
    exact hy
  have hk1 : 1 ≤ k := by omega
  have hcard : Nat.card {b : Out.baseOver (Sp K) ⟶ P.A // b ^ k = 1} = k ^ (2 * P.g) :=
    (h.mulN (Sp K) P k hk1).2.2.2.2 K (𝟙 _) hK
  have hM' : (M.pull e.inv).IsLB := LB.isLB_linComb hM _ _
  have hv' := vamp_pull e.inv _ M th hv
  rw [e.inv_hom_id_assoc] at hv'
  have H := GlobalTheory.card_zeros_on_torsion_le_of_symmetric_veryAmple h h₂ K P (M.pull e.inv) σ _ C d k hM' hs hv' (fun n hn => ⟨δ * n ^ P.g,
    by rw [mul_pow]; exact Nat.mul_le_mul_right _ hδ, by
      have hn' : (lbPow M n).IsLB := LB.isLB_linComb hM _ _
      have a := ((GlobalTheory.SecDim.lbPow_mul_and_pull_and_sectionsFiniteDim_iso_invariant K Y _ _ hn').2.2.2.2.2 _ e.symm _).1 (h0 n hn)
      rw [Iso.symm_hom, e.inv_hom_id_assoc] at a
      exact ((GlobalTheory.SecDim.lbPow_mul_and_pull_and_sectionsFiniteDim_iso_invariant K _ P.A.hom _ (LB.isLB_linComb hn' _ _)).2.1 _ (LB.isLB_linComb hM' _ _)
        ((GlobalTheory.SecDim.lbPow_mul_and_pull_and_sectionsFiniteDim_iso_invariant K Y (e.hom ≫ P.A.hom) M hM).2.2.2.2.1 _ e.inv n).symm).1 _ a⟩) hg hK (secPowPull τ e.inv) (by
      rw [← nonzeroLocus_secPowPull] at hz
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hz
      exact ⟨i, fun e => by rw [e, Scheme.basicOpen_zero] at hi; exact hi⟩)
  rw [nonzeroLocus_secPowPull, Nat.card_congr (Equiv.subtypeEquivRight (q := fun b => b ^ k = 1)
    fun x => ⟨fun a => a.1, fun a => ⟨a, hτ x a⟩⟩), hcard,
    show k ^ (2 * P.g) = k ^ 2 * k ^ (2 * P.g - 2) by rw [← pow_add]; congr 1; omega] at H
  have := Nat.le_of_mul_le_mul_right H (by positivity)
  nlinarith
end GlobalTheory.TorsionCut
