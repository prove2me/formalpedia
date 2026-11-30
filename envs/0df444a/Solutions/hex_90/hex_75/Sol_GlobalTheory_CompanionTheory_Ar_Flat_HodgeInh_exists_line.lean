-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.exists_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:35:34.589924+00:00
-- url     : https://prove2.me/submissions/e77e74cc-ce8d-4310-99ec-9b67be7442a6

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_89.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_degZero_hodge
import Theorems.hex_e2.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_prod_dual_eq
import Theorems.hex_da.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_loc_of_isVB
import Theorems.hex_7f.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_finrank_Ki
import Theorems.hex_60.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_exists_i
import Theorems.hex_06.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibLine_line_deg
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_0d.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_coordTie_charts
import Theorems.hex_15.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Lat_IsVBOn_dual
import Theorems.hex_bc.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Lat_exists_line
import Theorems.hex_e1.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_Lat_isVB_line
import Theorems.hex_fe.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_ProjCoord_eq_zero_of_dehom
import Theorems.hex_05.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_unitAt_prod
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
open HodgeDeterminantLattice
attribute [local instance] cyc
attribute [local instance] cm
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
theorem _root_.solution (o : Type) [CommRing o] [IsDomain o] [Algebra Ki o] (k : Type) [Field k] [Algebra o k] (ϖ : o)
    (hϖ : algebraMap o k ϖ = 0) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra o Ω) (σ : Ki →+* Ω) (ξ : Spec (CommRingCat.of Ω) ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 1)) o)), IsCptGen ξ ∧ ∀ d : ℕ, d ≠ 0 →
      ∃ (L : Lat ξ Ω) (𝓗 : HodgeLat L (scal Ω (chi σ)) cj 1), ¬ 𝓗.DegZero σ (algebraMap o Ω ϖ) := by
  obtain ⟨ω, h2, h0, hdvd⟩ := exists_i
  have hω : ω - cj ω ≠ 0 := by rw [h2]; exact mul_ne_zero two_ne_zero h0
  have hi := IsFractionRing.injective (MvPolynomial (Fin 1) o) (FractionRing (MvPolynomial (Fin 1) o))
  have hx : ∀ c : Option (Fin 1), algebraMap (MvPolynomial (Fin 1) o)
      (FractionRing (MvPolynomial (Fin 1) o)) (c.elim 1 MvPolynomial.X) ≠ 0 := fun c => by
    rw [map_ne_zero_iff _ hi]
    cases c with
    | none => exact one_ne_zero
    | some j => exact MvPolynomial.X_ne_zero j
  have hinj : ∀ (d : ℕ) (g : MvPolynomial (Option (Fin 1)) o), g.IsHomogeneous d →
      MvPolynomial.aeval (fun j : Option (Fin 1) => algebraMap (MvPolynomial (Fin 1) o)
        (FractionRing (MvPolynomial (Fin 1) o)) (j.elim 1 MvPolynomial.X)) g = 0 → g = 0 := fun d g hg h => by
    exact ProjCoord.eq_zero_of_dehom hg ((map_eq_zero_iff _ hi).1
      ((MvPolynomial.aeval_algebraMap_apply _ _ g).symm.trans h))
  obtain ⟨ξ, hT, e⟩ := ProjectiveLinePlaces.coordTie_charts _ hx none hinj (fun a => by
    have key : ∀ p : MvPolynomial (Fin 1) o, algebraMap _ (FractionRing (MvPolynomial (Fin 1) o)) p ∈
        Algebra.adjoin o (Set.range fun j : Option (Fin 1) =>
          algebraMap (MvPolynomial (Fin 1) o) (FractionRing (MvPolynomial (Fin 1) o))
            (j.elim 1 MvPolynomial.X) /
          algebraMap (MvPolynomial (Fin 1) o) (FractionRing (MvPolynomial (Fin 1) o)) 1) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C r =>
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
        exact Subalgebra.algebraMap_mem _ r
      | add p q hp hq =>
        rw [map_add]
        exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul]
        exact mul_mem hp (Algebra.subset_adjoin ⟨some i, by simp⟩)
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 1) o) a
    have h0 := (map_ne_zero_iff _ hi).2 (nonZeroDivisors.ne_zero hv)
    exact ⟨_, key u, _, key v, h0, div_mul_cancel₀ _ h0⟩)
  obtain ⟨Γ, hΓ⟩ := FibLine.line_deg _ hx hinj ξ hT.gen e k ϖ hϖ
  let σ : Ki →+* FractionRing (MvPolynomial (Fin 1) o) := (algebraMap o _).comp (algebraMap Ki o)
  have hσ : ∀ p a, σ a ∈ regAt ξ p := fun p a => by
    obtain ⟨c, hc⟩ := hT.cover p
    exact (hT.ring c hc.1 _).1 (Subalgebra.algebraMap_mem _ _) p hc
  refine ⟨_, inferInstance, inferInstance, σ, ξ, hT.gen, fun d hd => ?_⟩
  obtain ⟨L, hL⟩ := Lat.exists_line hT d
  refine ⟨L, hodge σ cj ω (fun p a => hσ p _) finrank_Ki hω hdvd L (L.prod L.dual) (fun p => ?_), fun h => hd ?_⟩
  · obtain ⟨U, hU, t, ht, h⟩ := loc_of_isVB (Lat.isVB_line hT hL) p
    refine ⟨U, hU, t, ht, fun q hq => ⟨h q hq, prod_dual_eq ht ?_ (h q hq)⟩⟩
    rw [chi, RingHom.comp_apply, ← map_inv₀]
    exact hσ q _
  · exact_mod_cast ((hΓ d L hL 0).1 ((degZero_hodge _ _ _ _ _ _ _ _ _ _ _).1 h Γ)).symm
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
