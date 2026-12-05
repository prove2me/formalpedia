-- Prove2me | solution 1 for GlobalTheory.ThetaVacuumAE.exists_fg_coord
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:11:30.42947+00:00
-- url     : https://prove2.me/submissions/e16cdc4c-e9b3-4208-83f9-fed44655daf0

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_87.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFinsetOfMemNhds
import Theorems.hex_c8.hex_3a.Thm_GlobalTheory_ThetaVacuumAE_fg_int
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaVacuumAE
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution {D : D7} (V : HSp D) :
    ∃ M : Submodule ℤ D.host.E, M.FG ∧ ∀ x ∈ L0c D V, ∀ i, x i ∈ M ∧ star (x i) ∈ M := by
  let P : Submodule (𝓞 D.host.E) D.host.E := ⨆ i, V.L0.map ((V.frame.coord i).restrictScalars (𝓞 D.host.E))
  have hP : P.FG := Submodule.fg_iSup _ fun i => V.standardTuple_isLattice.fg.map _
  have hx : ∀ x ∈ L0c D V, ∀ i, x i ∈ P := fun x hx i =>
    Submodule.mem_iSup_of_mem i ⟨_, hx, by simp [Finsupp.single_apply]⟩
  let c : D.host.E →ₗ[ℤ] D.host.E := (starRingEnd D.host.E).toAddMonoidHom.toIntLinearMap
  refine ⟨P.restrictScalars ℤ ⊔ (P.restrictScalars ℤ).map c, (fg_int hP).sup ((fg_int hP).map c), fun x h i =>
    ⟨Submodule.mem_sup_left (hx x h i), Submodule.mem_sup_right ⟨x i, hx x h i, rfl⟩⟩⟩
