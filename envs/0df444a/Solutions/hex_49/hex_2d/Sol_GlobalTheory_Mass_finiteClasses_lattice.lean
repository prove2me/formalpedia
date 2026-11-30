-- Prove2me | solution 1 for GlobalTheory.Mass.finiteClasses_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:04:51.295067+00:00
-- url     : https://prove2.me/submissions/ff2d0e6f-8724-4765-a03f-cca14550b1c2

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_fa.hex_64.Thm_GlobalTheory_Mass_finiteClasses_comap
import Theorems.hex_84.hex_99.Thm_GlobalTheory_Mass_map_swapPts_rat
import Theorems.hex_6a.hex_7e.Thm_Formalism_UG_Final_AdelicStabFiniteL
import Theorems.hex_ff.hex_03.Thm_Formalism_UG_Final_ClassSetFiniteL
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
variable {σ J}
namespace GlobalTheory.Mass
theorem _root_.solution (hσ : IsCMExt F E σ) (hJ : IsHermND σ J) (hd : IsTotDef σ J)
    (Λ : Submodule (𝓞 E) (Fin M → E)) (hΛ : Module.Finite (𝓞 E) Λ)
    (hsp : Submodule.span E (Λ : Set (Fin M → E)) = ⊤) :
    FiniteClasses (ratIn (Af F) σ J) (((levelAfL σ J Λ).subgroupOf (UPts σ J (Af F))).comap
      (swapPts (Af F) σ J : HA (Af F) σ J →* UPts σ J (Af F))) := by
  have hτ : ∀ τ : E →+* ℂ, τ.comp (σ : E →+* E) = (starRingEnd ℂ).comp τ :=
    fun τ => RingHom.ext (hσ.2.2.2 τ)
  have hH : IsHerm (σ : E →+* E) J := Matrix.ext fun i j => hJ.1 i j
  rw [finiteClasses_comap _ _ _ (swapPts (Af F) σ J).surjective (swapPts (Af F) σ J).injective.injOn,
    map_swapPts_rat]
  exact ⟨Formalism.UG.Final.ClassSetFiniteL F E _ σ J hτ hH hJ.2.isUnit hd Λ hΛ hsp,
    Formalism.UG.Final.AdelicStabFiniteL F E _ σ J hτ hH hJ.2.isUnit hd Λ hΛ hsp⟩
end GlobalTheory.Mass
