-- Prove2me | solution 1 for GlobalTheory.CrysIndep.exists_read
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:13.510961+00:00
-- url     : https://prove2.me/submissions/6b82c44d-b2a3-4333-81b1-6df2ba336f3c

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
import Definitions.hex_07.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismCrystalCoordinates
import Definitions.hex_71.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystalCoordinatesOverBreuilKisin
import Definitions.hex_46.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystalBasisTransportFreeOverPrism
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysIndep
namespace GlobalTheory.CrysIndep
theorem _root_.solution {Z O S W R N ι : Type} [CommRing Z] [CommRing O] [CommRing S] [CommRing W] [CommRing R]
    [Algebra Z O] [Algebra Z S] [Algebra Z W] [Algebra O R] [Module.Flat Z O] [AddCommGroup N]
    (ρ : S →ₐ[Z] W) (hρ : Function.Injective ρ) (g : S →+* R)
    (hg : ∀ z, g (algebraMap Z S z) = algebraMap O R (algebraMap Z O z)) (D : N →+ (ι → O ⊗[Z] W))
    (hD : ∀ x i, ∃ z, Algebra.TensorProduct.map (AlgHom.id O O) ρ z = D x i) :
    ∃ V : N →+ (ι → R), (∀ s x x' i, D x' i = ((1 : O) ⊗ₜ[Z] ρ s) * D x i → V x' i = g s * V x i) ∧
      (∀ (c : O) x i, D x i = algebraMap O _ c → V x i = algebraMap O R c) := by
  letI : Algebra Z R := ((algebraMap O R).comp (algebraMap Z O)).toAlgebra
  haveI : IsScalarTower Z O R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g' : S →ₐ[Z] R := { toRingHom := g, commutes' := hg }
  let Ψ : O ⊗[Z] S →ₐ[O] R :=
    Algebra.TensorProduct.lift (Algebra.ofId O R) g' fun _ _ => Commute.all _ _
  have hi : Function.Injective (Algebra.TensorProduct.map (AlgHom.id O O) ρ) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := O) ρ.toLinearMap hρ
  choose C hC using hD
  refine ⟨AddMonoidHom.mk' (fun x i => Ψ (C x i)) fun x y => funext fun i => ?_, fun s x x' i h => ?_,
    fun c x i h => ?_⟩
  · have : C (x + y) i = C x i + C y i := hi (by rw [map_add, hC, hC, hC, map_add, Pi.add_apply])
    change Ψ (C (x + y) i) = Ψ (C x i) + Ψ (C y i)
    rw [this, map_add]
  · have : C x' i = ((1 : O) ⊗ₜ[Z] s) * C x i := hi (by
      rw [map_mul, hC, hC, h, Algebra.TensorProduct.map_tmul]; rfl)
    change Ψ (C x' i) = g s * Ψ (C x i)
    rw [this, map_mul, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  · have : C x i = algebraMap O _ c := hi (by rw [hC, h, AlgHom.commutes])
    change Ψ (C x i) = _
    rw [this, AlgHom.commutes]
end GlobalTheory.CrysIndep
