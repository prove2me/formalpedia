-- Prove2me | solution 1 for GlobalTheory.GaloisQuotient.exists_sec_nonzeroLocus_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:16:21.548671+00:00
-- url     : https://prove2.me/submissions/f1c3d8c6-a3ad-4fae-8097-623ee114df47

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GaloisCoverDescentAndCartesianSquares
import Definitions.hex_20.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAffineCoverOfQuotient
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverTargetOfIsGaloisCover
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_FreeQuotient_coe_toInvariantsTensor
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_c2.hex_aa.Thm_GlobalTheory_ProjSpace_nonzeroLocus_formSec
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FreeQuotient.coe_toInvariantsTensor
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.GaloisQuotient
open TopologicalSpace
private theorem exists_homogeneous_mem_not_mem_finset_primes {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (J : Ideal A) (P : Finset (Ideal A))
    (hP : ∀ p ∈ P, p.IsPrime ∧ p.IsHomogeneous 𝒜 ∧ ∃ d, 0 < d ∧ ∃ g ∈ 𝒜 d, g ∈ J ∧ g ∉ p) :
    ∃ d, 0 < d ∧ ∃ f ∈ 𝒜 d, f ∈ J ∧ ∀ p ∈ P, f ∉ p := by
  classical
  induction P using Finset.strongInduction with
  | H P ih =>
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, 0, zero_mem _, zero_mem _, by simp⟩
  obtain ⟨q, hqP, hqmin⟩ := P.exists_minimal hne
  obtain ⟨d, hd, f, hf, hfJ, hfP⟩ := ih (P.erase q) (Finset.erase_ssubset hqP)
    (fun p hp => hP p (Finset.mem_of_mem_erase hp))
  by_cases hfq : f ∉ q
  · refine ⟨d, hd, f, hf, hfJ, fun p hp => ?_⟩
    by_cases hpq : p = q
    · rw [hpq]; exact hfq
    · exact hfP p (Finset.mem_erase.2 ⟨hpq, hp⟩)
  push Not at hfq
  obtain ⟨hqprime, -, e, he, g, hg, hgJ, hgq⟩ := hP q hqP
  have hx : ∀ p ∈ P.erase q, ∃ c, ∃ x ∈ 𝒜 c, x ∈ p ∧ x ∉ q := by
    intro p hp
    obtain ⟨hpne, hpP⟩ := Finset.mem_erase.1 hp
    obtain ⟨-, hphom, -⟩ := hP p hpP
    have hnle : ¬ p ≤ q := fun hle => hpne (le_antisymm hle (hqmin hpP hle))
    obtain ⟨y, hyp, hyq⟩ := Set.not_subset.1 hnle
    by_contra hcon
    push Not at hcon
    apply hyq
    rw [← DirectSum.sum_support_decompose 𝒜 y]
    exact Ideal.sum_mem _ fun c _ => hcon c _ (SetLike.coe_mem _) (hphom c hyp)
  choose! c x hx𝒜 hxp hxq using hx
  set C := ∑ p ∈ P.erase q, c p
  set h := ∏ p ∈ P.erase q, x p
  have hh : h ∈ 𝒜 C := SetLike.prod_mem_graded 𝒜 c x hx𝒜
  have hhq : h ∉ q := by
    intro hm
    obtain ⟨p, hp, hpq⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hqprime)).1 hm
    exact hxq p hp hpq
  have hhp : ∀ p ∈ P.erase q, h ∈ p := fun p hp => by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem x hp
    have hk' : h = x p * k := hk
    rw [hk']
    exact p.mul_mem_right _ (hxp p hp)
  have hpos : 0 < e + C := Nat.add_pos_left he _
  refine ⟨d * (e + C), Nat.mul_pos hd hpos, f ^ (e + C) + (g * h) ^ d, ?_, ?_, ?_⟩
  · refine Submodule.add_mem _ ?_ ?_
    · have h1 := SetLike.pow_mem_graded (e + C) hf
      rwa [smul_eq_mul, mul_comm] at h1
    · have h1 := SetLike.pow_mem_graded d (SetLike.mul_mem_graded hg hh)
      rwa [smul_eq_mul] at h1
  · exact J.add_mem (J.pow_mem_of_mem hfJ _ hpos) (J.pow_mem_of_mem (J.mul_mem_right _ hgJ) _ hd)
  · intro p hp hF
    by_cases hpq : p = q
    · rw [hpq] at hF
      have h1 : f ^ (e + C) ∈ q := q.pow_mem_of_mem hfq _ hpos
      have h2 : (g * h) ^ d ∈ q := (q.add_mem_iff_right h1).1 hF
      rcases hqprime.mem_or_mem (hqprime.mem_of_pow_mem _ h2) with h3 | h3
      · exact hgq h3
      · exact hhq h3
    · have hp' : p ∈ P.erase q := Finset.mem_erase.2 ⟨hpq, hp⟩
      have hpprime := (hP p hp).1
      have h2 : (g * h) ^ d ∈ p := p.pow_mem_of_mem (p.mul_mem_left _ (hhp p hp')) _ hd
      have h1 : f ^ (e + C) ∈ p := (p.add_mem_iff_left h2).1 hF
      exact hfP p hp' (hpprime.mem_of_pow_mem _ h1)
end GlobalTheory.GaloisQuotient
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.GaloisQuotient
open TopologicalSpace
namespace GlobalTheory.GaloisQuotient
theorem _root_.solution {R : Type} [CommRing R] {N : ℕ} {s : Set (PSpace R N)} (hs : s.Finite)
    (U : (PSpace R N).Opens) (hU : s ⊆ U) :
    ∃ n, 1 ≤ n ∧ ∃ t : (lbPow (ProjSpace.O1 R N) n).Sec,
      s ⊆ Out.nonzeroLocus t ∧ Out.nonzeroLocus t ≤ U ∧ IsAffineOpen (Out.nonzeroLocus t) := by
  classical
  let J : Ideal (MvPolynomial (Fin (N + 1)) R) :=
    (ProjectiveSpectrum.vanishingIdeal (𝒜 := ProjSpace.grading R N)
      {x | ¬ (x : PSpace R N) ∈ U}).toIdeal
  have hJ1 : ∀ f ∈ J, Proj.basicOpen (ProjSpace.grading R N) f ≤ U := fun f hf x hx => by
    by_contra hxU
    exact hx ((ProjectiveSpectrum.mem_vanishingIdeal _ f).1 hf x hxU)
  have hJ2 : ∀ g, Proj.basicOpen (ProjSpace.grading R N) g ≤ U → g ∈ J := fun g hg =>
    (ProjectiveSpectrum.mem_vanishingIdeal _ g).2 fun x hxU => by
      by_contra hgx
      exact hxU (hg hgx)
  have hgen : ∀ x : PSpace R N, x ∈ U → ∃ d, 0 < d ∧ ∃ g ∈ ProjSpace.grading R N d, g ∈ J ∧
      g ∉ (ProjectiveSpectrum.asHomogeneousIdeal (𝒜 := ProjSpace.grading R N) x).toIdeal := by
    intro x hxU
    obtain ⟨_, ⟨r, rfl⟩, hxr, hrU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.1 (Proj.isBasis_basicOpen (ProjSpace.grading R N)) hxU
    rw [Proj.basicOpen_eq_iSup_proj] at hxr
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 hxr
    have hkU : Proj.basicOpen (ProjSpace.grading R N) (GradedRing.proj (ProjSpace.grading R N) k r) ≤ U := by
      refine le_trans ?_ hrU
      rw [Proj.basicOpen_eq_iSup_proj (ProjSpace.grading R N) r]
      exact le_iSup (fun k => Proj.basicOpen (ProjSpace.grading R N) (GradedRing.proj (ProjSpace.grading R N) k r)) k
    obtain ⟨j, hj⟩ := ProjSpace.exists_mem_chart R N x
    refine ⟨k + 1, Nat.succ_pos k, GradedRing.proj (ProjSpace.grading R N) k r * MvPolynomial.X j, ?_, ?_, ?_⟩
    · refine SetLike.mul_mem_graded ?_ (ProjSpace.X_mem R N j)
      rw [GradedRing.proj_apply]
      exact SetLike.coe_mem _
    · apply hJ2
      rw [Proj.basicOpen_mul]
      exact inf_le_left.trans hkU
    · show x ∈ Proj.basicOpen (ProjSpace.grading R N) _
      rw [Proj.basicOpen_mul]
      exact ⟨hk, hj⟩
  obtain ⟨d, hd, f, hf, hfJ, hfP⟩ := exists_homogeneous_mem_not_mem_finset_primes (ProjSpace.grading R N) J
    (hs.toFinset.image fun x : PSpace R N =>
      (ProjectiveSpectrum.asHomogeneousIdeal (𝒜 := ProjSpace.grading R N) x).toIdeal)
    (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨ProjectiveSpectrum.isPrime _, HomogeneousIdeal.isHomogeneous _,
        hgen x (hU (hs.mem_toFinset.1 hx))⟩)
  have hfh : f.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d f).1 hf
  refine ⟨d, hd, ProjSpace.formSec d f hfh, ?_, ?_, ?_⟩
  · intro x hx
    rw [ProjSpace.nonzeroLocus_formSec]
    exact hfP _ (Finset.mem_image_of_mem _ (hs.mem_toFinset.2 hx))
  · rw [ProjSpace.nonzeroLocus_formSec]
    exact hJ1 f hfJ
  · rw [ProjSpace.nonzeroLocus_formSec]
    exact Proj.isAffineOpen_basicOpen _ f hf hd
end GlobalTheory.GaloisQuotient
