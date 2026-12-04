-- Prove2me | solution 1 for GlobalTheory.DblCos.img_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:20:22.665282+00:00
-- url     : https://prove2.me/submissions/8b3244aa-35aa-42c5-80b5-f5ed58d49157

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_a9.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemH0sub
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_94.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrincipleStatement
import Definitions.hex_23.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalLatticeClassesFiniteLocalOrbitsStatement
import Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalAutomorphismLocalExtensionMovesLatticesStatement
import Definitions.hex_45.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteDoubleCosetsRationalLocalLatticeStabilizer
import Theorems.hex_a1.hex_36.Thm_GlobalTheory_DblCos_img_mul
import Theorems.hex_77.hex_d0.Thm_GlobalTheory_DblCos_img_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DblCos
variable {D : D7}
namespace GlobalTheory.DblCos
theorem _root_.solution (p : PlF D) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (c g : Vp D p ≃ₗ[(D.s.atP p).Ep] Vp D p) (A B C : Submodule (M p).L.O (Vp D p))
    (h1 : C = LocNG.img c B) (h2 : C = LocNG.img g A) : LocNG.img (c⁻¹ * g) A = B := by
  rw [img_mul p M, ← h2, h1, ← img_mul p M, inv_mul_cancel, img_one p M]
end GlobalTheory.DblCos
