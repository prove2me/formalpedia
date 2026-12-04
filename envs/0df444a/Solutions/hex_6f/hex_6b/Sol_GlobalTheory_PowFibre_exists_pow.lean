-- Prove2me | solution 1 for GlobalTheory.PowFibre.exists_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:28:48.808643+00:00
-- url     : https://prove2.me/submissions/8cd9c473-37f5-4acc-a47c-4c2c6199a161

import Mathlib
import Definitions.hex_d1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicUniformisationPowerThetaKeyDatu
import Definitions.hex_a7.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolarisedAbelianSchemePower
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_86.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TestObj
import Definitions.hex_cd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPullbackEllipticModel
import Theorems.hex_2d.hex_0e.Thm_GlobalTheory_PowFibre_comp_incl_pr
import Theorems.hex_1e.hex_ea.Thm_GlobalTheory_PowFibre_isTangent_incl
import Theorems.hex_8c.hex_19.Thm_GlobalTheory_PowFibre_exists_pow_pullback
import Theorems.hex_d1.hex_40.Thm_GlobalTheory_PowFibre_incl_pull
import Theorems.hex_d7.hex_79.Thm_GlobalTheory_PowFibre_exists_powUnif_triv
import Theorems.hex_2a.hex_0f.Thm_GlobalTheory_CM_exists_polAV_isPowGrp
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_PowGrp_powers
import Theorems.hex_60.hex_b7.Thm_GlobalTheory_PowUnif_blockIn_apply
import Theorems.hex_fd.hex_67.Thm_GlobalTheory_PowUnif_blockPr_blockIn
import Theorems.hex_57.hex_2a.Thm_GlobalTheory_PowUnif_ex_zero
import Theorems.hex_96.hex_30.Thm_GlobalTheory_PowUnif_isDiff_map
import Theorems.hex_dc.hex_bf.Thm_GlobalTheory_PowUnif_pow_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowFibre
open PowUnif
namespace GlobalTheory.PowFibre
theorem _root_.solution : ∀ (R : Type) [CommRing R] (σ : R →+* ℂ) (P : Out.PolAV (Sp R)) (A' : Over (Sp ℂ)) [GrpObj A']
    (φ' : A'.left ⟶ P.A.left) (L' : LB A'.left) (u : HolUnif A' L' 1) (v : epsR R ⟶ P.A) (v' : epsR ℂ ⟶ A') (t : ℂ)
    (S : Set ℂ), IsAbelianScheme A' → SmoothOfRelativeDimension 1 A'.hom → IsGrpPullback A' P.A (spMap σ) φ' →
    (∀ w, w ∈ u.Λ ↔ w 0 ∈ S) → IsTangent v → IsTangent v' → v'.left ≫ φ' = spMap (Chart.dualMapR σ) ≫ v.left →
    u.IsDiff (fun _ ↦ t) v' → ∀ (g : ℕ) (j₀ : Fin g),
    ∃ (P₀ : Out.PolAV (Sp R)) (A₀ : Over (Sp ℂ)) (_ : GrpObj A₀) (φ₀ : A₀.left ⟶ P₀.A.left) (L₀ : LB A₀.left)
      (u₀ : HolUnif A₀ L₀ g) (v₀ : epsR R ⟶ P₀.A) (v₀' : epsR ℂ ⟶ A₀),
      IsAbelianScheme A₀ ∧ SmoothOfRelativeDimension g A₀.hom ∧ IsGrpPullback A₀ P₀.A (spMap σ) φ₀ ∧
      (∀ w, w ∈ u₀.Λ ↔ ∀ j, w j ∈ S) ∧ IsTangent v₀ ∧ IsTangent v₀' ∧
      v₀'.left ≫ φ₀ = spMap (Chart.dualMapR σ) ≫ v₀.left ∧ u₀.IsDiff (Pi.single j₀ t) v₀' := by
  intro R _ σ P A' _ φ' L' u v v' t S hA hsm hpb hΛ hv hv' hvv hdiff g j₀
  obtain ⟨P₀, p, -⟩ := GlobalTheory.CM.exists_polAV_isPowGrp R P g
  let p' := Out.powIsPowGrp A' g
  obtain ⟨φ₀, hφ₀, hpr⟩ := exists_pow_pullback p p' hpb
  let e : Fin g × Fin 1 ≃ Fin g := Equiv.prodUnique _ _
  obtain ⟨u₀, hΛ₀, hex⟩ := exists_powUnif_triv p' u e
  have hpow := PowGrp.powers _ _ _ g p'
  refine ⟨P₀, Out.powObj A' g, inferInstance, φ₀, _, u₀, v ≫ incl p j₀, v' ≫ incl p' j₀, hpow.2.2.2.1 hA,
    by simpa only [Nat.mul_one] using hpow.2.2.1 1 hsm, hφ₀, fun w => ?_, isTangent_incl p j₀ hv,
    isTangent_incl p' j₀ hv', ?_, ?_⟩
  · rw [hΛ₀]
    exact forall_congr' fun i => hΛ _
  · rw [Over.comp_left, Over.comp_left, Category.assoc, incl_pull p p' hpb hφ₀.1.w hpr, ← Category.assoc, hvv,
      Category.assoc]
  · have hT : ∀ z, u₀.ex (blockIn e j₀ z) = u.ex z ≫ incl p' j₀ := fun z => pow_hom_ext p' fun i' => by
      rw [hex, blockPr_blockIn, comp_incl_pr]
      split_ifs
      exacts [rfl, ex_zero u]
    have h := isDiff_map u u₀ (incl p' j₀) (blockIn e j₀) hT (isTangent_incl p' j₀ hv') hdiff
    have h₁ : blockIn e j₀ (fun _ => t) = Pi.single j₀ t := by
      rw [blockIn_apply]
      funext q
      simp only [Pi.single_apply, eq_comm (a := q)]
      rfl
    rwa [h₁] at h
end GlobalTheory.PowFibre
