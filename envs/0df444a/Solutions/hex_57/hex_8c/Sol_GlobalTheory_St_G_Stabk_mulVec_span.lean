-- Prove2me | solution 1 for GlobalTheory.St.G.Stabk.mulVec_span
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:22:22.235627+00:00
-- url     : https://prove2.me/submissions/921ae685-49c0-417f-a841-7dc3daae8968

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_78.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinkUnique
import Definitions.hex_05.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGram
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterization
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryDatumLevelPrimeSplitDegreeGramFacts
import Definitions.hex_d2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MiddleLatticeSelfDualAnisotropicPairingStatement
import Definitions.hex_63.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedColumnLatticeHasLevelAndDualGeneratorStatement
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLattice
import Theorems.hex_28.hex_bd.Thm_GlobalTheory_St_G_Stabk_smul_mem_subring
import Theorems.hex_98.hex_bc.Thm_GlobalTheory_St_G_Stabk_span_subring_ind
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Stabk
theorem solution {A : Type} [CommRing A] {n : Type} [Fintype n] {S : Subring A} (N : Submodule S (n → A))
    (G : Set (n → A)) (Y : Matrix n n A) (hg : ∀ x ∈ G, Y *ᵥ x ∈ N) : ∀ x ∈ Submodule.span S G, Y *ᵥ x ∈ N := by
  refine span_subring_ind S G (fun x => Y *ᵥ x ∈ N) ?_ ?_ ?_ hg
  · simp
  · intro x y hx hy
    simpa [Matrix.mulVec_add] using N.add_mem hx hy
  · intro a ha x hx
    simpa [Matrix.mulVec_smul] using smul_mem_subring N ha hx
