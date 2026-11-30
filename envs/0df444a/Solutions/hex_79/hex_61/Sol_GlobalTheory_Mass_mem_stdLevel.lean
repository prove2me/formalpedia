-- Prove2me | solution 1 for GlobalTheory.Mass.mem_stdLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:47:24.353177+00:00
-- url     : https://prove2.me/submissions/fe8835e1-0355-45ce-adc6-ad3f4fbdcd23

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_3f.hex_1a.Thm_GlobalTheory_Mass_coe_swapPts
import Theorems.hex_17.hex_7a.Thm_GlobalTheory_Mass_mem_stabGL_stdLat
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
namespace GlobalTheory.Mass
theorem _root_.solution (g : HA (Af F) σ J) : g ∈ stdLevel σ J ↔
    ∀ i j, (HA.mat (Af F) σ J g).1 i j ∈ intTens F E ∧ ((HA.mat (Af F) σ J g)⁻¹).1 i j ∈ intTens F E := by
  have : g ∈ stdLevel σ J ↔ (swapPts (Af F) σ J g : GL (Fin M) (E ⊗[F] Af F)) ∈
      stabGL (stdLat (n := Fin M) (A := E ⊗[F] Af F) (tensInt (F := F) (Af F) (intOE E) (intAd F))) :=
    ⟨fun h => h.2, fun h => ⟨(swapPts (Af F) σ J g).2, h⟩⟩
  rw [this, mem_stabGL_stdLat, coe_swapPts]
  rfl
end GlobalTheory.Mass
