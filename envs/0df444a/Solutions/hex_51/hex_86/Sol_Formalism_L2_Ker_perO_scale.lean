-- Prove2me | solution 1 for Formalism.L2.Ker.perO_scale
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T15:21:22.963599+00:00
-- url     : https://prove2.me/submissions/6b4c19aa-eb67-4214-b33d-6efb9a8242d0

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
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
theorem solution (AA0 : Submodule (𝓞 E) E) (N N₁ : Submodule (𝓞 E) (Sp E a)) (N' N₁' : Submodule (𝓞 E) (Sp E b)) (νa νb : 𝓞 E)
    (ha : ∀ y ∈ N₁, νa • y ∈ N) (hb : ∀ y ∈ N', νb • y ∈ N₁') : ∀ x ∈ perO AA0 N N', (νa * νb) • x ∈ perO AA0 N₁ N₁' := by
  have hsm : ∀ (h : HomE E a b) (s : 𝓞 E) (v : Sp E a), h (s • v) = s • h v := by
    intro h s v
    rw [← algebraMap_smul E s v, map_smul, algebraMap_smul]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, h, hh, rfl⟩ := hz
    apply Submodule.subset_span
    refine ⟨r, hr, (νa * νb) • h, ?_, ?_⟩
    · intro y hy
      have e : ((νa * νb) • h) y = νb • h (νa • y) := by
        rw [LinearMap.smul_apply, hsm, mul_comm, mul_smul]
      rw [e]
      exact hb _ (hh _ (ha y hy))
    · exact smul_comm _ _ _
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ ihx ihy => rw [smul_add]; exact add_mem ihx ihy
  | smul c x _ ih => rw [smul_comm]; exact Submodule.smul_mem _ c ih
