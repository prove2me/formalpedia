-- Prove2me | solution 1 for GlobalTheory.FunObj.HatFrame.mem_hatMx_homLat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:47:27.815497+00:00
-- url     : https://prove2.me/submissions/2365a631-be1d-4f0c-8110-b4b2682d906f

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Theorems.hex_42.hex_e1.Thm_GlobalTheory_FunObj_HatFrame_genGrp_le_frGrp
import Theorems.hex_f1.hex_5e.Thm_GlobalTheory_FunObj_HatFrame_frGrp_le_genGrp
import Theorems.hex_77.hex_e9.Thm_GlobalTheory_FunObj_HatFrame_mem_hatMx_iff
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.HatFrame
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FunObj.HatFrame
theorem _root_.solution : ∀ (D : D7) {m n : ℕ} (Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (Λ' : Submodule (𝓞 D.host.E) (Fin m → D.host.E)) (β : GL (Fin n) (Formalism.IndefR.Lev.EAf D)) (β' : GL (Fin m) (Formalism.IndefR.Lev.EAf D)), Formalism.L2.DIV.IsFrame β Λ → Formalism.L2.DIV.IsFrame β' Λ' → ∀ (𝔪 : Ideal (𝓞 D.host.E)) (z : Mx D m n), z ∈ GlobalTheory.ChiGrid.hatMx (𝔪 • GlobalTheory.ChiGrid.homLat Λ Λ') ↔ (∀ i j, infPart D (z i j) = 0) ∧ ∀ i j, ∃ s ∈ Formalism.L2.DIV.idS D.host.F 𝔪, (s : Formalism.IndefR.Lev.EAf D) = HMul.hMul (HMul.hMul (β'⁻¹).val (z.map (toEAf D))) β.val i j := by
  intro D m n Λ Λ' β β' hβ hβ' 𝔪 z
  rw [mem_hatMx_iff]
  exact and_congr_right fun _ => ⟨fun h => genGrp_le_frGrp hβ hβ' (H := GlobalTheory.ChiGrid.homLat Λ Λ') (fun _ hx => hx) 𝔪 h,
    fun h => frGrp_le_genGrp hβ hβ' (H := GlobalTheory.ChiGrid.homLat Λ Λ') (fun _ hx => hx) 𝔪 h⟩
end GlobalTheory.FunObj.HatFrame
