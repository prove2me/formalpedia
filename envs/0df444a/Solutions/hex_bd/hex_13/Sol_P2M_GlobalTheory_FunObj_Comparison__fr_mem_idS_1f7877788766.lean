-- Prove2me | solution 1 for P2M_GlobalTheory_FunObj_Comparison__fr_mem_idS_1f7877788766
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:06:56.436514+00:00
-- url     : https://prove2.me/submissions/58a6fc30-630a-4194-882d-314d24784662

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_4c.hex_ff.Thm_P2M_GlobalTheory_FunObj_Comparison__mem_hatMx_iff_92bd790438da
import Theorems.hex_77.hex_e9.Thm_GlobalTheory_FunObj_HatFrame_mem_hatMx_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable {m n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} {Λ' : Submodule (𝓞 D.host.E) (Fin m → D.host.E)}
  {β : GL (Fin n) (EAf D)} {β' : GL (Fin m) (EAf D)}
namespace GlobalTheory.FunObj.Comparison₂
theorem _root_.solution (hβ : IsFrame β Λ) (hβ' : IsFrame β' Λ') {𝔪 : Ideal (𝓞 D.host.E)}
    {y : Matrix (Fin m) (Fin n) D.host.E} (hy : y ∈ 𝔪 • homLat Λ Λ') (i : Fin m) (j : Fin n) :
    ∃ s ∈ idS D.host.F 𝔪, s.1 = fr β' β (y.map (eToEAf D)) i j :=
  ((mem_hatMx_iff hβ hβ' 𝔪 _).1 (AddSubgroup.subset_closure ⟨1, fun v => by
    rw [map_one]; exact one_mem _, y, hy, rfl⟩)).2 i j
end GlobalTheory.FunObj.Comparison₂
