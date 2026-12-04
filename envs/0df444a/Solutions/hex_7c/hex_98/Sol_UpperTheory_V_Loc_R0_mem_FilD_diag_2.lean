-- Prove2me | solution 2 for UpperTheory.V.Loc.R0.mem_FilD_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:12:34.054816+00:00
-- url     : https://prove2.me/submissions/cb311c01-7d13-4249-bdd8-043d9fa50840

import Definitions.hex_e6.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MemGKBot
import Definitions.hex_a1.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MemFilDDiag
import Theorems.hex_4b.hex_a0.Thm_UpperTheory_V_Loc_R0_tm_FilD
import Theorems.hex_da.hex_0f.Thm_UpperTheory_V_Loc_R0_sum_inc_pr
import Theorems.hex_01.hex_0c.Thm_UpperTheory_V_Loc_R0_proj_diag
import Theorems.hex_bc.hex_44.Thm_UpperTheory_V_Loc_R0_single_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.R0
variable {l : ℕ} [Fact l.Prime]
variable {G A : Type} [Group G] [CommRing A] [Algebra ℚ_[l] A] {n : ℕ}
variable {B : Type} [AddCommGroup B] [Module ℚ_[l] B]
variable {ρ : G →* GL (Fin n) A} {κ : Fin n → G →* Aˣ}
  (hρ : ∀ g, (ρ g : Matrix (Fin n) (Fin n) A) = Matrix.diagonal fun a => (κ a g : A))
include hρ
namespace UpperTheory.V.Loc.R0
theorem _root_.solution (φ : G →* GQ l) (i : ℤ) (y : (Fin n → A) ⊗[ℚ_[l]] Bdr l) :
    y ∈ FilD φ (colRep ρ) i ↔ ∀ a, pr l _ a y ∈ FilD φ (chRep (κ a)) i := by
  refine ⟨fun h a => tm_FilD φ _ (proj_diag hρ a) h, fun h => ?_⟩
  rw [← sum_inc_pr y]
  exact Submodule.sum_mem _ fun a _ => tm_FilD φ _ (single_diag hρ a) (h a)
end UpperTheory.V.Loc.R0
