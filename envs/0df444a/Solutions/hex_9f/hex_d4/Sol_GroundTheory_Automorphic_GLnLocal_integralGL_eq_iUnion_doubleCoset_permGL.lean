-- Prove2me | solution 1 for GroundTheory.Automorphic.GLnLocal.integralGL_eq_iUnion_doubleCoset_permGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:10:21.671727+00:00
-- url     : https://prove2.me/submissions/df5beacc-a87b-401a-a8a8-21e9ff7ab44c

import Mathlib
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_d0.hex_7d.Def_GroundTheory_AutomorphicForms_GLnLattice
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_14.hex_6f.Def_GroundTheory_AutomorphicForms_AffineBruhat
import Theorems.hex_d6.hex_86.Thm_GroundTheory_Automorphic_GLnLocal_iwahori_le_integralGL
import Theorems.hex_69.hex_3d.Thm_GroundTheory_Automorphic_GLnLocal_exists_mem_doubleCoset_affineWeylGL
import Theorems.hex_30.hex_22.Thm_GroundTheory_Automorphic_GLnLocal_affineWeylGL_inr
import Theorems.hex_c5.hex_9f.Thm_GroundTheory_Automorphic_GLnLocal_permGL_mem_integralGL
import Theorems.hex_01.hex_df.Thm_GroundTheory_Automorphic_GLnLocal_affineWeylGL_mem_integralGL_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Matrix DoubleCoset ValuativeRel
open GroundTheory.Automorphic.GLnLocal
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ)
local notation "ϖ" => ((uniformizer F : 𝒪[F]) : F)
namespace GroundTheory.Automorphic.GLnLocal
theorem _root_.solution :
    (integralGL F n : Set (GL (Fin n) F)) =
      ⋃ σ : Equiv.Perm (Fin n), doubleCoset (permGL F σ) (iwahori F n) (iwahori F n) := by
  ext k
  constructor
  · intro hk
    obtain ⟨w, hw⟩ := exists_mem_doubleCoset_affineWeylGL F n k
    obtain ⟨x, hx, y, hy, hxy⟩ := mem_doubleCoset.mp hw
    have hwK : affineWeylGL F n w ∈ integralGL F n := by
      have : affineWeylGL F n w = x⁻¹ * k * y⁻¹ := by
        rw [hxy]
        group
      rw [this]
      exact (integralGL F n).mul_mem ((integralGL F n).mul_mem
        ((integralGL F n).inv_mem (iwahori_le_integralGL F n hx)) hk)
        ((integralGL F n).inv_mem (iwahori_le_integralGL F n hy))
    have hleft := (affineWeylGL_mem_integralGL_iff F n w).mp hwK
    have hw' : w = SemidirectProduct.inr w.right := SemidirectProduct.ext hleft rfl
    refine Set.mem_iUnion.mpr ⟨w.right, ?_⟩
    rw [← affineWeylGL_inr, ← hw']
    exact hw
  · intro hk
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hk
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_doubleCoset.mp hσ
    exact (integralGL F n).mul_mem ((integralGL F n).mul_mem (iwahori_le_integralGL F n hx)
      (permGL_mem_integralGL F n σ)) (iwahori_le_integralGL F n hy)
end GroundTheory.Automorphic.GLnLocal
