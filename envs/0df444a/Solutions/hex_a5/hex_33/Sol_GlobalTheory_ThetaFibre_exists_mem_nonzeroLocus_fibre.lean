-- Prove2me | solution 1 for GlobalTheory.ThetaFibre.exists_mem_nonzeroLocus_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:40:49.16196+00:00
-- url     : https://prove2.me/submissions/d10fabc5-8580-4882-a571-1b994110b554

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsionImports
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnivBasis
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTwistBasisOffPrime
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_f0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMemNonzeroLocusFibreOfSecBasis
import Theorems.hex_6e.hex_c4.Thm_GlobalTheory_ThetaFibre_exists_clear_sval
import Theorems.hex_2c.hex_ff.Thm_GlobalTheory_AmpleSpan_isUnit_gs_iff
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_AmpleSpan_mem_nonzeroLocus_iff_gs
import Theorems.hex_1d.hex_c8.Thm_GlobalTheory_ThetaReal_exists_univBasis
import Theorems.hex_d3.hex_13.Thm_GlobalTheory_VVRank_pullM_comp
import Theorems.hex_fd.hex_73.Thm_GlobalTheory_VVRank_sv_pullS
import Theorems.hex_a5.hex_ff.Thm_GlobalTheory_VVRank_sval_pullTo
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaFibre
open TwistLoc VVRank
namespace GlobalTheory.ThetaFibre
theorem _root_.solution : SecBaseChangeAnySt → ∀ (R : Type) [CommRing R] (P : PolAV (Sp R)) (th : LB.Sec (LPow P.A P.L 1 (baseOver (Sp R)))), IsSecBasis _ (fun _ : Fin 1 => th) → ∀ s : Sp R, ∃ y ∈ nonzeroLocus th, P.A.hom ((snd (baseOver (Sp R)) P.A).left y) = s := by
  intro hS R _ P th hth s
  obtain ⟨V, hV, b, hb⟩ := ThetaReal.exists_univBasis hS P 1 le_rfl s
  have hp : s.asIdeal.IsPrime := s.isPrime
  let Rp := Localization.AtPrime s.asIdeal
  let k := IsLocalRing.ResidueField Rp
  let Tp : Over (Sp R) := Over.mk (spMap (algebraMap R Rp))
  let Tk : Over (Sp R) := Over.mk (spMap (IsLocalRing.residue Rp) ≫ spMap (algebraMap R Rp))
  let hk : Tk ⟶ Tp := Over.homMk (spMap (IsLocalRing.residue Rp)) rfl
  let u : Tp ⟶ baseOver (Sp R) := Over.homMk Tp.hom (Category.comp_id _)
  have hr : Set.range (spMap (algebraMap R Rp)) ⊆ Set.range V.ι := by
    rintro _ ⟨q, rfl⟩
    refine (Scheme.Opens.range_ι V).ge ?_
    refine Specializes.mem_open ?_ V.isOpen hV
    refine (PrimeSpectrum.le_iff_specializes _ _).1 fun x hx => ?_
    by_contra hx'
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
      (IsLocalization.map_units Rp (⟨x, hx'⟩ : s.asIdeal.primeCompl)))
  let v : Tp ⟶ overRes (T := baseOver (Sp R)) V := Over.homMk (IsOpenImmersion.lift V.ι _ hr) (by
    show IsOpenImmersion.lift V.ι _ hr ≫ V.ι ≫ 𝟙 _ = spMap (algebraMap R Rp)
    rw [Category.comp_id, IsOpenImmersion.lift_fac])
  let i₀ : Fin (1 ^ P.g) := ⟨0, by simp⟩
  let bp : LB.Sec (LPow P.A P.L 1 Tp) := pullS P.A _ v (SecM.toSec P.A (b i₀))
  have haff : IsAffine Tk.left := inferInstanceAs (IsAffine (Spec _))
  have hnt : Nontrivial Γ(Tk.left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom.domain_nontrivial
  obtain ⟨c, hc⟩ := hb Tk (hk ≫ v)
  have hne : (SecM.ofSec P.A (pullS P.A 1 hk bp) : SecM P.A P.L 1 Tk) ≠ 0 := fun h0 =>
    c.ne_zero i₀ ((hc i₀).trans ((pullM_comp P.A P.isLB _ hk v _).symm.trans h0))
  have hsm := P.isAb.smooth
  have hpr := P.isAb.proper
  have hred : IsReduced (Tk ⊗ P.A).left :=
    have : IsReduced Tk.left := inferInstanceAs (IsReduced (Spec (CommRingCat.of k)))
    have : Smooth (fst Tk P.A).left := inferInstanceAs (Smooth (pullback.fst Tk.hom P.A.hom))
    GlobalTheory.isReduced_of_smooth_of_isReduced (fst Tk P.A).left
  obtain ⟨z, hz⟩ : ∃ z, z ∈ nonzeroLocus (pullS P.A 1 hk bp) := by
    by_contra hn
    exact hne (Subtype.ext (funext fun j => eq_zero_of_basicOpen_eq_bot ((pullS P.A 1 hk bp).f j)
      (eq_bot_iff.2 fun y hy => (hn ⟨y, TopologicalSpace.Opens.mem_iSup.2 ⟨j, hy⟩⟩).elim)))
  have : CompactSpace P.A.left := QuasiCompact.compactSpace_of_compactSpace P.A.hom
  have : QuasiSeparatedSpace P.A.left := (quasiSeparated_iff_quasiSeparatedSpace P.A.hom).mp inferInstance
  have H : IsPullback (snd Tp P.A).left (fst Tp P.A).left P.A.hom (spMap (algebraMap R Rp)) :=
    (IsPullback.of_hasPullback Tp.hom P.A.hom).flip
  obtain ⟨t, ht, σ, hσ⟩ := exists_clear_sval s.asIdeal.primeCompl H P.isLB (fun _ : Fin 1 => 𝟙 P.A.left)
    (fun _ => (snd Tp P.A).left) (fun _ => Category.comp_id _) (fun _ => 1) bp
  obtain ⟨a, ha, -⟩ := hth (pullTo (φ' := fun _ : Fin 1 => (snd (baseOver (Sp R)) P.A).left) σ
    (snd (baseOver (Sp R)) P.A).left (fun _ => Category.comp_id _))
  choose J hJ using fun χ : (Tk ⊗ P.A).left ⟶ P.A.left => exists_chart P.isLB (χ z)
  have hJ' : Good P.L z J := hJ
  let r : (Tk ⊗ P.A).left ⟶ (Tp ⊗ P.A).left := 𝟙 _ ≫ (hk ▷ P.A).left
  let ρ : (Tk ⊗ P.A).left ⟶ (baseOver (Sp R) ⊗ P.A).left := r ≫ (u ▷ P.A).left
  have e₁ : ρ ≫ (snd (baseOver (Sp R)) P.A).left = r ≫ (snd Tp P.A).left := by
    rw [Category.assoc, whisker_snd_left]
  have e₂ : r ≫ (snd Tp P.A).left ≫ P.A.hom = (fst Tk P.A).left ≫ Tk.hom := by
    rw [Category.assoc, Category.id_comp, ← Category.assoc, whisker_snd_left, Over.w, Over.w]
  have hs : ((fst Tk P.A).left ≫ Tk.hom) z = s := by
    show spMap (algebraMap R Rp) (spMap (IsLocalRing.residue Rp) ((fst Tk P.A).left z)) = s
    generalize (fst Tk P.A).left z = w
    obtain rfl : w = (IsLocalRing.closedPoint k : PrimeSpectrum k) :=
      Subsingleton.elim (α := PrimeSpectrum k) _ _
    have : spMap (IsLocalRing.residue Rp) (IsLocalRing.closedPoint k : PrimeSpectrum k) =
        (IsLocalRing.closedPoint Rp : PrimeSpectrum Rp) := IsLocalRing.comap_closedPoint (IsLocalRing.residue Rp)
    rw [this]
    exact PrimeSpectrum.ext (Localization.AtPrime.comap_maximalIdeal (I := s.asIdeal))
  have u₁ : IsUnit (sv P.A bp r z J) := by
    rw [← sv_pullS P.A 1 hk bp (𝟙 _) z hJ']
    exact (AmpleSpan.mem_nonzeroLocus_iff_gs _ (𝟙 _) z (hJ'.mem (fun _ : Fin 1 => (snd Tk P.A).left) _)).1 hz
  have u₂ : IsUnit (gc (r ≫ (snd Tp P.A).left ≫ P.A.hom) z t) := by
    rw [gc, AmpleSpan.isUnit_gs_iff _ z ⊤ trivial, e₂, hs]
    exact (basicOpen_eq_of_affine (R := CommRingCat.of R) t).ge ht
  have u₃ := u₂.mul u₁
  have hm := hJ'.mem (fun _ : Fin 1 => (snd (baseOver (Sp R)) P.A).left) ρ
  have e₃ := IsComb.gs (π := (fst (baseOver (Sp R)) P.A).left) ha ρ z _ hm
  rw [Fin.sum_univ_one] at e₃
  have e₄ := sval_pullTo (φ' := fun _ : Fin 1 => (snd (baseOver (Sp R)) P.A).left) σ
    (snd (baseOver (Sp R)) P.A).left (fun _ => Category.comp_id _) ρ z hJ'
  rw [e₁, hσ _ r z J hJ'] at e₄
  refine ⟨ρ z, (AmpleSpan.mem_nonzeroLocus_iff_gs th ρ z hm).2
    (isUnit_of_mul_isUnit_right ((congrArg IsUnit (e₃.symm.trans e₄)).mpr u₃)), ?_⟩
  show ((ρ ≫ (snd (baseOver (Sp R)) P.A).left) ≫ P.A.hom) z = s
  rw [e₁, Category.assoc, e₂, hs]
end GlobalTheory.ThetaFibre
