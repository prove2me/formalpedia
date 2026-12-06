-- Prove2me | solution 2 for GlobalTheory.St.G.Stabk.gen_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:44:31.579565+00:00
-- url     : https://prove2.me/submissions/b6588c74-22ac-41d9-916e-f0e44680dabe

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
namespace GlobalTheory.St.G.Stabk
theorem _root_.solution {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {S : Subring A}
    (N : Submodule S (n → A)) (Y : Matrix n n A) {p q : n → A} {a : A} (ha : a ∈ S) (hp : p ∈ N)
    (hYp : Y *ᵥ p ∈ N) (hq : (Y - 1) *ᵥ q ∈ N) : (Y - 1) *ᵥ (p + a • q) ∈ N := by
  have e : (Y - 1) *ᵥ (p + a • q) = (Y *ᵥ p - p) + a • ((Y - 1) *ᵥ q) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [e]
  exact N.add_mem (N.sub_mem hYp hp) (smul_mem_subring N ha hq)
end GlobalTheory.St.G.Stabk
