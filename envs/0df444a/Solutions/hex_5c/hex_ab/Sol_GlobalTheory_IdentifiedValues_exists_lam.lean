-- Prove2me | solution 1 for GlobalTheory.IdentifiedValues.exists_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:17:40.125638+00:00
-- url     : https://prove2.me/submissions/a06b0188-f94f-460e-bf59-cece916418e6

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_67.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesIsoFieldPullback
import Definitions.hex_a7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitGeneratingSectionPullbackField
import Definitions.hex_d4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGeometricValuesIsoOfIdentificationDvr
import Theorems.hex_79.hex_ae.Thm_GlobalTheory_GenSecField_sval_eq_zero
import Theorems.hex_d3.hex_f2.Thm_GlobalTheory_IndivisibleSection_secIsMul_of_sval
import Theorems.hex_98.hex_eb.Thm_GlobalTheory_IndivisibleSection_sval_of_secIsMul
import Theorems.hex_c2.hex_f0.Thm_GlobalTheory_SecPull_existsUnique_secPull
import Theorems.hex_98.hex_31.Thm_GlobalTheory_TauTwist_unitAt_val
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_9a.hex_88.Thm_P2M_GlobalTheory_GenSecField_cst_zero__ebf3ce8594e0
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.IdentifiedValues
open GlobalTheory.TorusExt GlobalTheory.ArcPull GlobalTheory.ArcTransport GlobalTheory.ValuesPullIso
open GlobalTheory.PsiEvenPull (proj)
open ReciprocityTheory.ChartRestriction.G.DVR (cP)
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
namespace GlobalTheory.IdentifiedValues
theorem _root_.solution (hφ : φ.Flat) {N N' : NumD F} (ν : NumOf D F N) (ν' : NumOf D' F N') (z : Sp F) :
    ∃ lam : ((Sp F).presheaf.stalk z)ˣ, ∀ x : TF (R := R') F ⟶ D'.P.A,
      sval (Z := Sp F) ν.th (x.left ≫ proj hD) z ν.J =
        (lam * om hD.w z ν.J ν'.J x.left).val * sval (Z := Sp F) ν'.th x.left z ν'.J := by
  have hc : ∀ _ : Fin 1, 𝟙 D'.P.A.left ≫ proj hD = proj hD ≫ 𝟙 D.P.A.left :=
    fun _ => (Category.id_comp _).trans (Category.comp_id _).symm
  obtain ⟨a, ha, -⟩ := SecPull.existsUnique_secPull _ _ _ _ D.P.L D'.P.L _ D.P.isLB D'.P.isLB hD.w hD.w_gen (Fin 1)
    (fun _ => 𝟙 _) (fun _ => 𝟙 _) (fun _ => ((1 : ℕ) : ℤ)) (proj hD) hc ν.th
  obtain ⟨c, hac⟩ := ν'.th_gen a
  have key : ∀ (Z : Scheme.{0}) (r : Z ⟶ D'.P.A.left) (z : Z) J J', Good D.P.L z J → Good D'.P.L z J' →
      sval ν.th (r ≫ proj hD) z J =
        cst (r ≫ D'.P.A.hom) z c * (om hD.w z J J' r).val * sval ν'.th r z J' := fun Z r z J J' hJ hJ' => by
    have e := FamFieldPull.IsSecPull.val ha hc r z hJ hJ'
    rw [IndivisibleSection.sval_of_secIsMul (p := D'.P.A.hom) hac r z hJ', Fin.prod_univ_one, Category.comp_id,
      zpow_natCast, pow_one] at e
    exact e.trans ((mul_left_comm _ _ _).trans (_root_.mul_assoc _ _ _).symm)
  by_cases h : c = 0
  · subst h
    have : IsProper D.P.A.hom := D.P.isAb.proper
    have : CompactSpace D.P.A.left := QuasiCompact.compactSpace_of_compactSpace D.P.A.hom
    have : QuasiSeparatedSpace D.P.A.left := quasiSeparatedSpace_of_quasiSeparated D.P.A.hom
    have h₀ : ReciprocityTheory.ChartRestriction.G.DVR.SecIsMul D'.P.A.hom (0 : R') ν'.th ν'.th :=
      IndivisibleSection.secIsMul_of_sval D'.P.isLB fun y J' hJ' => by
      rw [GenSecField.cst_zero', zero_mul]
      refine GenSecField.sval_eq_zero hφ (pull_grp hD).1 D.P.isLB D'.P.isLB hD.w_gen ν.th_gen
        (fun x J hJ => ?_) ν'.th y hJ'
      obtain ⟨I, hI⟩ := DegPull.exists_good' D'.P.isLB x
      have e := key _ (𝟙 _) x J I hJ hI
      rwa [Category.id_comp, GenSecField.cst_zero', zero_mul, zero_mul] at e
    refine ⟨1, fun x => ?_⟩
    have e := key (Sp F) x.left z ν.J ν'.J (good ν z) (good ν' z)
    rw [IndivisibleSection.sval_of_secIsMul h₀ _ z (good ν' z), GenSecField.cst_zero', zero_mul, zero_mul] at e
    have e' := IndivisibleSection.sval_of_secIsMul h₀ (show Sp F ⟶ _ from x.left) z (good ν' z)
    rw [GenSecField.cst_zero', zero_mul] at e'
    exact e.trans ((congrArg _ e').trans (mul_zero _)).symm
  · let u : (FractionRing R')ˣ := Units.mk0 (algebraMap R' _ c) fun e =>
      h (IsFractionRing.injective R' (FractionRing R') (e.trans (map_zero _).symm))
    refine ⟨TauTwist.unitAt (Z := Sp F) (jFK (R := R') F) z u, fun x => ?_⟩
    refine (key (Sp F) x.left z ν.J ν'.J (good ν z) (good ν' z)).trans (congrArg₂ (· * ·) ?_ rfl)
    rw [Units.val_mul, TauTwist.unitAt_val]
    refine congrArg₂ (· * ·) ?_ rfl
    exact (congrArg (fun q => cst (Z := Sp F) q z c) (Over.w x)).trans
      (cst_comp (Z := Sp F) (jFK (R := R') F) (algebraMap R' (FractionRing R')) z c)
end GlobalTheory.IdentifiedValues
