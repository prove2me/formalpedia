-- Prove2me | solution 1 for GlobalTheory.Mass.map_swapPts_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:23:56.07008+00:00
-- url     : https://prove2.me/submissions/a8af198c-b516-41fb-b793-f9ca6e4e4a07

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_3f.hex_1a.Thm_GlobalTheory_Mass_coe_swapPts
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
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
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
namespace GlobalTheory.Mass
theorem _root_.solution :
    (ratIn R σ J).map (swapPts R σ J : HA R σ J →* UPts σ J R) =
      (ratPts σ J R).subgroupOf (UPts σ J R) := by
  have key : ∀ u : GL (Fin M) E, bc (swapTens F E R : R ⊗[F] E →+* E ⊗[F] R) (bc (inclR R) u) =
      bc (inclE (F := F) R) u := fun u => Units.ext rfl
  ext x
  obtain ⟨g, rfl⟩ := (swapPts R σ J).surjective x
  constructor
  · rintro ⟨g', ⟨u, hu, e⟩, e'⟩
    refine ⟨u, hu, ?_⟩
    have e'' : swapPts R σ J g' = swapPts R σ J g := e'
    change _ = ((swapPts R σ J g : UPts σ J R) : GL (Fin M) (E ⊗[F] R))
    rw [← e'', coe_swapPts, ← key, e]
    rfl
  · rintro ⟨u, hu, e⟩
    refine ⟨g, ⟨u, hu, ?_⟩, rfl⟩
    have e' : bc (inclE (F := F) R) u = ((swapPts R σ J g : UPts σ J R) : GL (Fin M) (E ⊗[F] R)) := e
    rw [coe_swapPts, ← key] at e'
    exact Units.ext (Matrix.map_injective (swapTens F E R).injective (congrArg Units.val e'))
end GlobalTheory.Mass
