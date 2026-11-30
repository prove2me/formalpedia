-- Prove2me | solution 1 for GlobalTheory.KeyPow.exists_sec_fibre_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:01:38.630478+00:00
-- url     : https://prove2.me/submissions/5c7cb5f0-3f2e-4dd8-869f-a943e6778c0c

import Mathlib
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_4c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsMulPullSec
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Definitions.hex_b1.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsLocalModelOfIntegral
import Theorems.hex_2e.hex_df.Thm_GlobalTheory_MulPullSec_isUnit_gs_iff
import Theorems.hex_43.hex_04.Thm_GlobalTheory_MulPullSec_mem_nonzeroLocus_iff
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_da.hex_a2.Thm_GlobalTheory_isReduced_scheme_of_smooth_of_isIntegrallyClosed
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyPow
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.KeyPow
theorem _root_.solution (hT : Out.SecTwistSt) {S X : Scheme.{0}} (P : Out.PolAV S) {R : Type} [CommRing R]
    [IsLocalRing R] {t : Sp R ⟶ S} {φ : X ⟶ P.A.left} {q : X ⟶ Sp R} (hp : IsPullback φ q P.A.hom t) :
    ∃ th : (P.L.pull φ).Sec, ∀ s : Sp R, ∃ z : X, q z = s ∧ z ∈ Out.nonzeroLocus th := by
  have := P.isAb.comm
  have := P.isAb.smooth
  let k := IsLocalRing.ResidueField R
  let T : Over S := Over.mk t
  let T' : Over S := Over.mk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ t)
  let ν : T' ⟶ T := Over.homMk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) rfl
  have e : ∀ T : Over S, Out.translPt P.A (1 : T ⟶ P.A) = snd T P.A := fun T => by
    show (fst T P.A ≫ 1) * snd T P.A = _
    rw [MonObj.comp_one, _root_.one_mul]
  obtain ⟨⟨b, hb⟩, -⟩ := hT _ P 1 le_rfl k (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ t) 1
  obtain ⟨-, hl⟩ := hT _ P 1 le_rfl R t 1
  have i₀ : Fin (1 ^ P.g) := ⟨0, by simp⟩
  have su : ∀ {M : Type} [AddCommMonoid M] (q : Fin (1 ^ P.g) → M), ∑ i, q i = q i₀ := fun q =>
    Finset.sum_eq_single i₀ (fun a _ h => absurd (Fin.ext (by have := a.2; have := i₀.2; simp at *; omega)) h) (by simp)
  have nz : ∃ j, (b i₀).f j ≠ 0 := by
    by_contra b0
    push Not at b0
    obtain ⟨r, -, hu⟩ := hb (b i₀)
    have := (hu (fun _ => 0) fun k => (b0 k).trans ((su _).trans
      ((congrArg (_ * ·) (b0 k)).trans (mul_zero _))).symm).trans (hu (fun _ => 1) fun k => (b0 k).trans
      ((su _).trans ((congrArg (_ * ·) (b0 k)).trans (mul_zero _))).symm).symm
    exact zero_ne_one ((Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.injective
      ((map_zero _).trans ((congrFun this i₀).trans (map_one _).symm)))
  have : Smooth (fst T' P.A).left := inferInstanceAs (Smooth (pullback.fst T'.hom P.A.hom))
  have : IsReduced (T' ⊗ P.A).left := isReduced_scheme_of_smooth_of_isIntegrallyClosed k (fst T' P.A).left
  obtain ⟨j, hj⟩ := nz
  obtain ⟨z, hz⟩ : ∃ z, z ∈ (T' ⊗ P.A).left.basicOpen ((b i₀).f j) := by
    by_contra hn
    exact hj ((basicOpen_eq_bot_iff _).1 (eq_bot_iff.2 fun z hz => hn ⟨z, hz⟩))
  have hν : (ν ▷ P.A).left ≫ (snd T P.A).left = (snd T' P.A).left := congrArg (fun q => q.left) (whiskerRight_snd ν P.A)
  have hν' : (ν ▷ P.A).left ≫ (fst T P.A).left = (fst T' P.A).left ≫ ν.left :=
    congrArg (fun q => q.left) (whiskerRight_fst ν P.A)
  obtain ⟨sb, hsb⟩ := exists_sec P.isLB (K' := Fin 2)
    (φ' := fun k => (ν ▷ P.A).left ≫ ![(snd T P.A).left, (Out.translPt P.A (1 : T ⟶ P.A)).left] k)
    (ε' := ![((1 : ℕ) : ℤ) - 1, 1]) (fun U _ k => by
      rw [e, e, Fin.prod_univ_two, Fin.prod_univ_two]
      exact congrArg₂ (· * ·) (congrArg (fun f => k f ^ _) hν.symm) (congrArg (fun f => k f ^ _) hν.symm)) (b i₀)
  obtain ⟨s, hs⟩ := hl sb
  have hz' : (ν ▷ P.A).left z ∈ Out.nonzeroLocus s := by
    choose J hJ using fun χ : (T' ⊗ P.A).left ⟶ P.A.left => exists_chart P.isLB (χ z)
    have u := (MulPullSec.mem_nonzeroLocus_iff (b i₀) (𝟙 _) z hJ).1 (Opens.mem_iSup.2 ⟨j, hz⟩)
    rw [← hsb _ _ z J hJ] at u
    have hm := Good.mem hJ (fun k => (ν ▷ P.A).left ≫ ![(snd T P.A).left, (Out.translPt P.A (1 : T ⟶ P.A)).left] k) (𝟙 _)
    have hm' := Out.wchart_comp_le P.L _ _ _ hm
    have u' := (congrArg IsUnit ((congrArg (gs _ z _) (hs _)).trans
      ((gs_res _ z _ hm _).trans (gs_pull (𝟙 _) (ν ▷ P.A).left z _ hm' _)))).mp u
    exact Opens.mem_iSup.2 ⟨_, (MulPullSec.isUnit_gs_iff (𝟙 _ ≫ (ν ▷ P.A).left) z _ hm' _).1 u'⟩
  let ρ : X ⟶ (T ⊗ P.A).left := pullback.lift q φ hp.w.symm
  have ρ₂ : ρ ≫ (snd T P.A).left = φ := pullback.lift_snd _ _ _
  have ρ₁ : ρ ≫ (fst T P.A).left = q := pullback.lift_fst _ _ _
  let σ : (T ⊗ P.A).left ⟶ X := hp.lift (snd T P.A).left (fst T P.A).left pullback.condition.symm
  have σ₂ : σ ≫ φ = (snd T P.A).left := hp.lift_fst _ _ _
  have σ₁ : σ ≫ q = (fst T P.A).left := hp.lift_snd _ _ _
  have σρ : σ ≫ ρ = 𝟙 _ := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) ρ₁).trans (σ₁.trans (Category.id_comp _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) ρ₂).trans (σ₂.trans (Category.id_comp _).symm))
  have h1 : (LB.oneGen P.L (Y := X)).IsGen := fun i j =>
    (map_one _).trans ((congrArg₂ (· * ·) (Fintype.prod_empty _) (map_one _)).trans (_root_.mul_one _)).symm
  obtain ⟨th, hth⟩ := exists_sec P.isLB (K' := PUnit) (φ' := fun _ => φ) (ε' := fun _ => 1) (fun U _ k => by
      rw [e, Fintype.prod_sum_type, Fin.prod_univ_two, Fintype.prod_empty, Fintype.prod_unique]
      show k (ρ ≫ (snd T P.A).left) ^ (((1 : ℕ) : ℤ) - 1) * k (ρ ≫ (snd T P.A).left) ^ (1 : ℤ) * 1 = k φ ^ (1 : ℤ)
      rw [ρ₂]; simp) (pullMulSec s ρ _ h1)
  have hy : σ ((ν ▷ P.A).left z) ∈ Out.nonzeroLocus th := by
    choose J hJ using fun χ : (T ⊗ P.A).left ⟶ P.A.left => exists_chart P.isLB (χ ((ν ▷ P.A).left z))
    refine (MulPullSec.mem_nonzeroLocus_iff th σ _ hJ).2 ?_
    rw [hth _ _ _ J hJ, sval_pullMulSec s ρ _ _ _ _ hJ, Units.isUnit_mul_units, σρ]
    exact (MulPullSec.mem_nonzeroLocus_iff s (𝟙 _) _ hJ).1 hz'
  have hc : q (σ ((ν ▷ P.A).left z)) = IsLocalRing.closedPoint R := by
    refine (congrArg (fun f => f z) ((congrArg ((ν ▷ P.A).left ≫ ·) σ₁).trans hν')).trans ?_
    refine Eq.trans ?_ (IsLocalRing.comap_closedPoint (IsLocalRing.residue R))
    exact congrArg (PrimeSpectrum.comap (IsLocalRing.residue R)) (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  have : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) hp ‹_›
  have ht := (IsLocalRing.closedPoint_mem_iff (R := R) ⟨_, q.isOpenMap _ (Out.nonzeroLocus th).isOpen⟩).1 ⟨_, hy, hc⟩
  refine ⟨th, fun s => ?_⟩
  obtain ⟨y, h₁, h₂⟩ := (congrArg (fun U => s ∈ U) ht).mpr trivial
  exact ⟨y, h₂, h₁⟩
end GlobalTheory.KeyPow
