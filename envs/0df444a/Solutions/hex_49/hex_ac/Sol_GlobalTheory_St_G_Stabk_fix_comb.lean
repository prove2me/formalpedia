-- Prove2me | solution 1 for GlobalTheory.St.G.Stabk.fix_comb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:58:03.1832+00:00
-- url     : https://prove2.me/submissions/4a7d029e-3cd9-4eac-9b17-db33cbba6f59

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
import Theorems.hex_c2.hex_aa.Thm_GlobalTheory_St_G_Stabk_ic_add
import Theorems.hex_63.hex_f1.Thm_GlobalTheory_St_G_Stabk_ic_smul
import Theorems.hex_4b.hex_03.Thm_GlobalTheory_St_G_Stabk_ic_sum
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
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
variable {X u}
theorem solution (h : Hfin X u) (c c' : Fin D.R.rS → D.host.E) :
    X.B.I.fmat (h : X.B.I.Gf) *ᵥ ic X (∑ a, c a • X.eX a + ∑ a, c' a • X.fY a) =
      ic X (∑ a, c a • X.eX a + ∑ a, c' a • X.fY a) := by
  have he : ∀ a, X.B.I.fmat (h : X.B.I.Gf) *ᵥ ic X (X.eX a) = ic X (X.eX a) := fun a =>
    h.2 (X.eR a) (Set.mem_union_left _ (Set.mem_union_left _ ⟨a, rfl⟩))
  have hf : ∀ a, X.B.I.fmat (h : X.B.I.Gf) *ᵥ ic X (X.fY a) = ic X (X.fY a) := fun a =>
    h.2 (X.fR a) (Set.mem_union_left _ (Set.mem_union_right _ ⟨a, rfl⟩))
  rw [ic_add, ic_sum, ic_sum]
  simp only [ic_smul, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, he, hf]
