-- Prove2me | solution 1 for GlobalTheory.OriginCohom.finrank_cechLB_homology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:18:33.753457+00:00
-- url     : https://prove2.me/submissions/f94bbe0f-e99b-409f-a97e-14f883b3bebb

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_1b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AcyclicityLemmaDepthDifferentialCokernelsFiniteL
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_7d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MumfordBundleCechFiniteVanishesOffOrigin
import Definitions.hex_4e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBallQuotientEqSumMulFdeg
import Definitions.hex_ab.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CokerDualMapEquivResidueFieldOfOrigin
import Definitions.hex_f2.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularLocalRingAndRingKrullDimEqOfPolAV
import Definitions.hex_2f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankMumfordBundleCechHomologyOrigin
import Theorems.hex_68.hex_3c.Thm_GlobalTheory_OriginCohom_finrank_homology
import Theorems.hex_b9.hex_15.Thm_GlobalTheory_OriginCohom_nonempty_homology_restrictScalars_equiv
import Theorems.hex_b8.hex_0f.Thm_GlobalTheory_OriginCohom_lbIso_pull_pull_comp
import Theorems.hex_cd.hex_70.Thm_GlobalTheory_MumfordLocal_coker_dualMap_equiv_residueField_of_origin
import Theorems.hex_9d.hex_7e.Thm_GlobalTheory_MumfordSupport_cohomology_finite_and_vanishes_off_origin
import Theorems.hex_51.hex_ba.Thm_GlobalTheory_isRegularLocalRing_and_ringKrullDim_eq_of_polAV
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.OriginCohom
namespace GlobalTheory.OriginCohom
theorem _root_.solution :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ P.A.left) (Y : Scheme.{0}) (π : Y ⟶ (P.A ⊗ P.A).left) (f : Y ⟶ Spec (CommRingCat.of R)), IsPullback π f (fst P.A P.A).left t → IsOpenImmersion t → (∃ p q, t p = η[P.A].left q) → ∀ D : Fin (P.g + 1) → Y.Opens, (∀ i, IsAffineOpen (D i)) → ⨆ i, D i = ⊤ → ∀ n, Module.Finite K ((cechLB (f ≫ t ≫ P.A.hom) ((translDiff P.A P.L (𝟙 P.A)).pull π) D).homology n) ∧ Module.finrank K ((cechLB (f ≫ t ≫ P.A.hom) ((translDiff P.A P.L (𝟙 P.A)).pull π) D).homology n) = if n = P.g then 1 else 0 := by
  intro K _ _ P R _ t Y π f H ht ⟨p, q, hpq⟩ D hD hc n
  have hsm : Smooth P.A.hom := P.isAb.smooth
  have hpr : IsProper P.A.hom := P.isAb.proper
  let φ : CommRingCat.of K ⟶ CommRingCat.of R := Spec.preimage (t ≫ P.A.hom)
  let _ : Algebra K R := φ.hom.toAlgebra
  have hφ : t ≫ P.A.hom = Spec.map (CommRingCat.ofHom (algebraMap K R)) :=
    (Spec.map_preimage _).symm
  have hft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K R))) :=
    hφ ▸ inferInstance
  have : Algebra.FiniteType K R := RingHom.finiteType_algebraMap.1
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 hft)
  let o : Spec (CommRingCat.of K) ⟶ P.A.left := η[P.A].left
  have ho : o ≫ P.A.hom = 𝟙 _ := Over.w η[P.A]
  have hr : Set.range o ⊆ Set.range t := by
    rintro _ ⟨x, rfl⟩
    exact ⟨p, hpq.trans (congrArg o (Subsingleton.elim _ _))⟩
  let c : CommRingCat.of R ⟶ CommRingCat.of K := Spec.preimage (IsOpenImmersion.lift t o hr)
  have hco : Spec.map c ≫ t = o := by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  have hcφ : CommRingCat.ofHom (algebraMap K R) ≫ c = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← hφ, ← Category.assoc, hco, ho, Spec.map_id]
  let χ₀ : R →ₐ[K] K := ⟨c.hom, fun r => congrArg (fun u => u.hom r) hcφ⟩
  have hmax : (RingHom.ker χ₀).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun r => ⟨algebraMap K R r, χ₀.commutes r⟩
  have hprime : (RingHom.ker c.hom).IsPrime := hmax.isPrime
  let O := Localization.AtPrime (RingHom.ker χ₀)
  have hloc : IsLocalization.AtPrime O (RingHom.ker c.hom) :=
    inferInstanceAs (IsLocalization.AtPrime O (RingHom.ker χ₀))
  obtain ⟨hreg, hdim⟩ :=
    isRegularLocalRing_and_ringKrullDim_eq_of_polAV K P R t (RingHom.ker χ₀) O ht
  obtain ⟨-, hflat, hfin, hsupp⟩ := MumfordSupport.cohomology_finite_and_vanishes_off_origin K P R t Y π f H ht _ D hD hc
  have hF : (translDiff P.A P.L (𝟙 P.A)).IsLB := LB.isLB_linComb P.isLB _ _
  have hsep₀ : IsSeparated (fst P.A P.A).left :=
    inferInstanceAs (IsSeparated (pullback.fst P.A.hom P.A.hom))
  have hsep : IsSeparated f := MorphismProperty.of_isPullback H hsep₀
  have : IsSeparated (terminal.from Y) := by
    rw [← terminal.comp_from f]
    infer_instance
  have hDs (s : Finset (Fin (P.g + 1))) (hs : s.Nonempty) : IsAffineOpen (⨅ i ∈ s, D i) :=
    IsAffineOpen.biInf _ (Finset.finite_toSet _) hs fun i _ => hD i
  let j := Spec.map (CommRingCat.ofHom (algebraMap R O))
  have H' := IsPullback.of_hasPullback f j
  obtain ⟨w, hw⟩ := lbIso_pull_pull_comp hF π (pullback.fst f j)
  let e := cechLBBaseChangeIso (LB.isLB_pull hF π) H' hDs ≪≫
    cechLBCongr _ _ (LB.isLB_pull (LB.isLB_pull hF π) _) (LB.isLB_pull hF _) w hw
  obtain ⟨h₁, h₂⟩ := finrank_homology K R χ₀ O P.g hdim _
    (fun p hp => isZero_cechLB_X _ _ _ (by rw [Fintype.card_fin]; exact hp)) hflat hfin
    (fun χ hχ => hsupp χ.toRingHom
      (by
        rw [Category.assoc, hφ, ← Spec.map_comp, ← Spec.map_id]
        congr 1
        ext r
        exact χ.commutes r)
      (fun h => hχ (by
        have h' : CommRingCat.ofHom χ.toRingHom = c :=
          Spec.map_injective ((cancel_mono t).1 (h.trans hco.symm))
        ext r
        exact congrArg (fun u => u.hom r) h'))) _ e
    (fun E ψ hE hψ => GlobalTheory.MumfordLocal.coker_dualMap_equiv_residueField_of_origin K P R t c.hom O (j ≫ t) _ (pullback.fst f j ≫ π)
      (pullback.snd f j) (H'.paste_horiz H) ht hco rfl _ _ E ψ
      (fun i => isAffineOpen_preimage_of_isPullback H' (hD i))
      (by rw [← Scheme.Hom.preimage_iSup, hc]; rfl) hE hψ) n
  obtain ⟨e₀⟩ := nonempty_homology_restrictScalars_equiv (algebraMap K R) f (f ≫ t ≫ P.A.hom)
    (by rw [hφ]) ((translDiff P.A P.L (𝟙 P.A)).pull π) D n
  exact ⟨Module.Finite.equiv e₀.symm, e₀.finrank_eq.trans h₂⟩
end GlobalTheory.OriginCohom
