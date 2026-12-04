-- Prove2me | solution 2 for Formalism.L2.Ker.perO_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:25:37.8258+00:00
-- url     : https://prove2.me/submissions/04198c12-3d87-4884-8f01-5b27ad4e23f6

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_66.hex_40.Thm_Formalism_L2_Ker_homO_scale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
variable {a b : ℕ}
namespace Formalism.L2.Ker
theorem _root_.solution (AA0 : Submodule (𝓞 E) E) (N N₁ : Submodule (𝓞 E) (Sp E a)) (N' N₁' : Submodule (𝓞 E) (Sp E b)) (νa νb : 𝓞 E)
    (ha : ∀ y ∈ N₁, νa • y ∈ N) (hb : ∀ y ∈ N', νb • y ∈ N₁') : ∀ x ∈ perO AA0 N N', (νa * νb) • x ∈ perO AA0 N₁ N₁' := by
  have hle : perO AA0 N N' ≤ (perO AA0 N₁ N₁').comap ((νa * νb) • (LinearMap.id : HomE E a b →ₗ[𝓞 E] HomE E a b)) := by
    apply Submodule.span_le.2
    rintro _ ⟨r, hr, x, hx, rfl⟩
    show (νa * νb) • (r • x) ∈ perO AA0 N₁ N₁'
    rw [smul_comm]
    exact Submodule.subset_span ⟨r, hr, _, homO_scale N N₁ N' N₁' νa νb ha hb hx, rfl⟩
  exact fun x hx => hle hx
end Formalism.L2.Ker
