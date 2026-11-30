-- Prove2me | solution 1 for GlobalTheory.ExtLB.exists_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:46:38.274392+00:00
-- url     : https://prove2.me/submissions/2b366a20-595d-4938-806f-35be6155368b

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_74.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormal
import Theorems.hex_c5.hex_df.Thm_GlobalTheory_ExtLB_top_le
import Theorems.hex_7d.hex_6c.Thm_GlobalTheory_ExtLB_exists_lift
import Theorems.hex_16.hex_95.Thm_GlobalTheory_ExtLB_isUnit_sv
import Theorems.hex_9e.hex_62.Thm_GlobalTheory_ExtLB_quot_eq
import Theorems.hex_e2.hex_88.Thm_GlobalTheory_ExtLB_exists_sv_eq
import Theorems.hex_18.hex_64.Thm_GlobalTheory_ExtLB_exists_eq_of_traits
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_67.hex_df.Thm_GlobalTheory_exists_complete_discreteValuationRing_dominating
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ExtLB
open IsLocalRing
variable {X : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
variable {L : LB X}
namespace GlobalTheory.ExtLB
theorem _root_.solution : ∀ (Z : Scheme.{0}) [CompactSpace Z] [QuasiSeparatedSpace Z] (AA : LB Z), AA.IsLB → (∀ z : Z, ∃ (d : ℕ) (s : H0 AA d), 1 ≤ d ∧ z ∈ nonzeroLocus s ∧ IsAffineOpen (nonzeroLocus s)) → ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [IsIntegrallyClosed R] [CharZero R] (x : Sp (FractionRing R) ⟶ Z) (e : LB.Gen (AA.pull x)), e.IsGen → (∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], CDvr W → ∀ (φ : R →+* W) (gam : FractionRing R →+* FractionRing W), (∀ r, gam (algebraMap R _ r) = algebraMap W _ (φ r)) → ∃ χ : Sp W ⟶ Z, spMap gam ≫ x = jK W ≫ χ ∧ ∃ e' : LB.Gen (AA.pull χ), e'.IsGen ∧ ∀ z J, Good AA z J → val (L := AA) (φ := fun _ : PUnit => x) (ε := fun _ => 1) e (spMap gam) z J = val (L := AA) (φ := fun _ : PUnit => χ) (ε := fun _ => 1) e' (jK W) z J) → ∃ χ : Sp R ⟶ Z, jK R ≫ χ = x := by
  intro Z _ _ AA hL amp R _ _ _ _ _ _ x e he H
  by_cases hR : IsField R
  · obtain ⟨d, s, -, hz, hs⟩ := amp (x (cp _))
    refine exists_lift _ (IsFractionRing.injective R _) x hs (top_le x hz) fun a => ?_
    exact (IsField.localization_map_bijective (M := nonZeroDivisors R) zero_notMem_nonZeroDivisors hR).2 _
  obtain ⟨i, hi⟩ := exists_chart hL (x (cp _))
  have h := top_le x hi
  have key : ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], CDvr W → ∀ (φ : R →+* W)
      (gam : FractionRing R →+* FractionRing W), (∀ r, gam (algebraMap R _ r) = algebraMap W _ (φ r)) →
      ∃ z : Z, ∀ (d : ℕ) (s : H0 AA d), ∃ w : W, gam (sv s x h * ((gv e h)⁻¹ ^ d).val) = algebraMap W _ w ∧
        (z ∈ nonzeroLocus s → IsUnit w) := by
    intro W _ _ _ hW φ gam hg
    obtain ⟨χ, hc, e', -, hv⟩ := H W hW φ gam hg
    obtain ⟨i', hi'⟩ := exists_chart hL (χ (cp _))
    exact ⟨χ (cp _), fun d s => ⟨_, quot_eq hL gam (algebraMap W _) hc e he e' hv h (top_le χ hi') s,
      fun hz => ((isUnit_sv s χ _).2 hz).mul (Units.isUnit _)⟩⟩
  have int : ∀ (d : ℕ) (s : H0 AA d), ∃ r : R, algebraMap R _ r = sv s x h * ((gv e h)⁻¹ ^ d).val := fun d s =>
    exists_eq_of_traits _ fun W _ _ _ hW φ gam hg => by
      obtain ⟨z, hz⟩ := key W hW φ gam hg
      exact (hz d s).imp fun _ => And.left
  obtain ⟨W, _, _, _, _, φ, hφ, _⟩ := exists_complete_discreteValuationRing_dominating R hR
  have inj : Function.Injective ((algebraMap W (FractionRing W)).comp φ) := (IsFractionRing.injective W _).comp hφ
  have hg : ∀ r, IsFractionRing.lift (K := FractionRing R) inj (algebraMap R _ r) = algebraMap W _ (φ r) :=
    fun r => IsFractionRing.lift_algebraMap inj r
  obtain ⟨z, hz⟩ := key W ⟨inferInstance, inferInstance, charZero_of_injective_ringHom hφ⟩ φ _ hg
  obtain ⟨d, s, -, hzs, hs⟩ := amp z
  obtain ⟨w, hw, hu⟩ := hz d s
  obtain ⟨r, hr⟩ := int d s
  rw [← hr, hg] at hw
  have hru : IsUnit r := (isUnit_map_iff φ r).1 (IsFractionRing.injective W _ hw ▸ hu hzs)
  have hx : x (cp _) ∈ nonzeroLocus s :=
    (isUnit_sv s x h).1 (isUnit_of_mul_isUnit_left (hr ▸ hru.map (algebraMap R (FractionRing R))))
  refine exists_lift _ (IsFractionRing.injective R _) x hs (top_le x hx) fun a => ?_
  obtain ⟨m, t, ht⟩ := exists_sv_eq hL s x h (top_le x hx) a
  obtain ⟨r', hr'⟩ := int _ t
  obtain ⟨u, rfl⟩ := hru
  refine ⟨r' * (u⁻¹ ^ m).val, ?_⟩
  rw [map_mul, hr', ht, pow_mul, Units.val_pow_eq_pow_val _ m, mul_right_comm (_ ^ m), ← mul_pow, ← hr, ← map_pow,
    mul_right_comm, ← map_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow,
    Units.val_one, map_one, _root_.one_mul]
end GlobalTheory.ExtLB
