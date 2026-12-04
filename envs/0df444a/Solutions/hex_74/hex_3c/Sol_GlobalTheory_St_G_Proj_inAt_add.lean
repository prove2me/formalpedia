-- Prove2me | solution 1 for GlobalTheory.St.G.Proj.inAt_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:11:32.708483+00:00
-- url     : https://prove2.me/submissions/48577012-8108-4186-80b4-968553f66118

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_6c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGramStatement
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_c3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Proj
open Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace GlobalTheory.St.G.Proj
theorem _root_.solution {x y : VA X.B.I} (hx : InAt X.B.I X.B.g X.B.g x) (hy : InAt X.B.I X.B.g X.B.g y) :
    InAt X.B.I X.B.g X.B.g (x + y) := by
  obtain ⟨c, hc, hcx⟩ := hx
  obtain ⟨d, hd, hdy⟩ := hy
  refine ⟨c * d, Nat.coprime_mul_iff_left.2 ⟨hc, hd⟩, ?_⟩
  have e : (((c * d : ℕ)) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • (x + y) =
      (d : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • ((c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • x) +
      (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • ((d : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • y) := by
    rw [smul_add, smul_smul, smul_smul, Nat.cast_mul, mul_comm (d : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)]
  rw [e]
  exact add_mem (natsmul_mem X _ hcx) (natsmul_mem X _ hdy)
end GlobalTheory.St.G.Proj
