-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Descend.tensor_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:06:16.108442+00:00
-- url     : https://prove2.me/submissions/6e92d367-f1d2-43ff-827a-c977c0141064

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_1b.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineLatticeGenericSectionsStatement
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_3c.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompare
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat TensorProduct
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Descend
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
namespace GlobalTheory.CompanionTheory.Ar.Flat.Descend
theorem _root_.solution {O K Ω C B : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
    [Field Ω] [Algebra O Ω] [Algebra K Ω] [IsScalarTower O K Ω] [Field C] [Algebra O C] [Algebra K C]
    [IsScalarTower O K C] [CommRing B] [Algebra O B] (ev : B →ₐ[O] Ω) (hev : Function.Injective ev) :
    ∃ ι : B ⊗[O] C →+* Ω ⊗[K] C, Function.Injective ι ∧ ∀ b c, ι (b ⊗ₜ[O] c) = ev b ⊗ₜ[K] c := by
  classical
  haveI : Module.Flat O K := IsLocalization.flat K (nonZeroDivisors O)
  haveI : Module.Flat O C := Module.Flat.trans O K C
  have hcs := IsLocalization.tensorProduct_compatibleSMul (nonZeroDivisors O) K Ω C
  let e := TensorProduct.equivOfCompatibleSMul O K Ω Ω C
  letI : Algebra O (Ω ⊗[K] C) := ((algebraMap K (Ω ⊗[K] C)).comp (algebraMap O K)).toAlgebra
  let g1 : B →ₐ[O] Ω ⊗[K] C :=
    { toRingHom := (Algebra.TensorProduct.includeLeftRingHom : Ω →+* Ω ⊗[K] C).comp ev.toRingHom
      commutes' := fun o => by
        show (ev (algebraMap O B o)) ⊗ₜ[K] (1 : C) = algebraMap K (Ω ⊗[K] C) (algebraMap O K o)
        rw [ev.commutes, Algebra.TensorProduct.algebraMap_apply, ← IsScalarTower.algebraMap_apply] }
  let g2 : C →ₐ[O] Ω ⊗[K] C :=
    { toRingHom := (Algebra.TensorProduct.includeRight : C →ₐ[K] Ω ⊗[K] C).toRingHom
      commutes' := fun o => by
        show (Algebra.TensorProduct.includeRight : C →ₐ[K] Ω ⊗[K] C) (algebraMap O C o) =
          algebraMap K (Ω ⊗[K] C) (algebraMap O K o)
        rw [IsScalarTower.algebraMap_apply O K C, AlgHom.commutes] }
  let ι : B ⊗[O] C →+* Ω ⊗[K] C := (Algebra.TensorProduct.productMap g1 g2).toRingHom
  have hι : ∀ b c, ι (b ⊗ₜ[O] c) = ev b ⊗ₜ[K] c := by
    intro b c
    show g1 b * g2 c = _
    show (ev b ⊗ₜ[K] (1 : C)) * ((1 : Ω) ⊗ₜ[K] c) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  refine ⟨ι, ?_, hι⟩
  have hE : ∀ z, e (ι z) = (ev.toLinearMap.rTensor C) z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => rw [hι]; rfl
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]
  intro a b hab
  have h := congrArg e hab
  rw [hE, hE] at h
  exact Module.Flat.rTensor_preserves_injective_linearMap _ hev h
end GlobalTheory.CompanionTheory.Ar.Flat.Descend
