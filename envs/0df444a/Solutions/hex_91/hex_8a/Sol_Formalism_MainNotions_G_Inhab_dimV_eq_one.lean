-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.dimV_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:14:28.324423+00:00
-- url     : https://prove2.me/submissions/2f2324c2-1eaf-4bc3-82b1-6122264c540a

import Definitions.hex_8d.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
import Definitions.hex_ee.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExampleFunctionModuleEqSpan
import Theorems.hex_41.hex_45.Thm_Formalism_MainNotions_G_Inhab_Vsp_le
import Theorems.hex_2e.hex_0c.Thm_Formalism_MainNotions_G_Inhab_dimV_le_one
import Theorems.hex_f6.hex_d8.Thm_Formalism_MainNotions_G_Inhab_one_mem_Vsp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution (K : Type) [Field K] {n' m : ℕ} : dimV K (fun _ _ => 0 : Fin n' → Fin (m + 1) → ℤ) = 1 := by
  apply le_antisymm (dimV_le_one K)
  unfold dimV
  have : FiniteDimensional K ↥(Vsp K (fun _ _ => 0 : Fin n' → Fin (m + 1) → ℤ)) :=
    Submodule.finiteDimensional_of_le (Vsp_le K)
  rw [Nat.succ_le_iff, Module.finrank_pos_iff_exists_ne_zero]
  exact ⟨⟨1, one_mem_Vsp K⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩
end Formalism.MainNotions.G.Inhab
