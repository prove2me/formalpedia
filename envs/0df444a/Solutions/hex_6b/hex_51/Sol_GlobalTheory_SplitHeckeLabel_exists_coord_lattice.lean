-- Prove2me | solution 1 for GlobalTheory.SplitHeckeLabel.exists_coord_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:11:31.973053+00:00
-- url     : https://prove2.me/submissions/ace380d4-0fc8-4a2f-8e49-0c85268bcb53

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeElementaryDivisors
import Definitions.hex_2f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleOfValued
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix Formalism.L2.Theta
  Formalism.IndefR.Mult
open scoped TensorProduct
open GlobalTheory GlobalTheory.SplitHeckeLabel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SplitHeckeLabel
theorem _root_.solution {D : D7} (V : HSp D) : ∃ L : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E),
    (L : Set (Fin V.rank → D.host.E)) = L0c D V ∧ L.FG ∧
      Submodule.span D.host.E (L : Set (Fin V.rank → D.host.E)) = ⊤ := by
  let ι := V.frame.equivFun
  refine ⟨V.L0.map (ι.restrictScalars (𝓞 D.host.E)).toLinearMap, ?_, V.standardTuple_isLattice.fg.map _, ?_⟩
  · ext x
    rw [SetLike.mem_coe, Submodule.mem_map_equiv]
    change ι.symm x ∈ V.L0 ↔ ∑ i, x i • V.frame i ∈ V.L0
    rw [Module.Basis.equivFun_symm_apply]
  · have : ((V.L0.map (ι.restrictScalars (𝓞 D.host.E)).toLinearMap : Submodule _ _) : Set _) =
        ι.toLinearMap '' (V.L0 : Set V.V) := rfl
    rw [this, Submodule.span_image, V.standardTuple_isLattice.span_eq_top, Submodule.map_top, LinearEquiv.range]
end GlobalTheory.SplitHeckeLabel
