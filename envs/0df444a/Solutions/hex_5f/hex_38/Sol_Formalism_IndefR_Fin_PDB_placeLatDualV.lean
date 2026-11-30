-- Prove2me | solution 1 for Formalism.IndefR.Fin.PDB.placeLatDualV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:33:26.761486+00:00
-- url     : https://prove2.me/submissions/88a23ac7-00b1-49d8-a219-0d13d20fd707

import Definitions.hex_b4.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualBSt
import Definitions.hex_d5.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherLast
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Theorems.hex_5a.hex_2b.Thm_Formalism_IndefR_Fin_PDB_idemSum_mul_fI
import Theorems.hex_f3.hex_7e.Thm_Formalism_IndefR_Fin_PDB_natMul_sum
import Theorems.hex_b4.hex_46.Thm_Formalism_IndefR_Fin_PDB_single_mul_fI_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace Formalism.IndefR.Fin.PDB
theorem _root_.solution (D : D7) : PlaceLatDualV D := by
  classical
  intro ψ _ S T ΛS ΛT hS hT P e he e₁ he₁ x hx
  have hf : e₁ * fI D = e₁ := by
    rcases he₁ with rfl | rfl
    · exact (idemSum_mul_fI he).1
    · exact (idemSum_mul_fI he).2
  have hxf : ∀ i j, x i j * fI D = x i j := fun i j => by
    calc x i j * fI D = e₁ * x i j * fI D := by rw [hx i j]
      _ = (e₁ * fI D) * x i j := by ring
      _ = x i j := by rw [hf, hx i j]
  have hQ : ∀ i j, ∃ k : ℕ, 0 < k ∧ k • Matrix.single i j (x i j) ∈ latAll S T ΛS ΛT := fun i j => by
    have := single_mul_fI_mem hS hT i j (x i j)
    rwa [hxf] at this
  rw [Matrix.matrix_eq_sum_single x]
  exact natMul_sum _ _ fun i _ => natMul_sum _ _ fun j _ => hQ i j
end Formalism.IndefR.Fin.PDB
