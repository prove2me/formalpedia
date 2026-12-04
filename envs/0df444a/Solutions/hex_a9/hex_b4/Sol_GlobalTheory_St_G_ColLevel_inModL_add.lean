-- Prove2me | solution 1 for GlobalTheory.St.G.ColLevel.inModL_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:18:51.724011+00:00
-- url     : https://prove2.me/submissions/baebf891-9e9c-4146-87e8-030c419c9ce8

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_11.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumnsStatement
import Definitions.hex_46.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLatticeStatement
import Definitions.hex_3b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemColumnLevelIffMemLinkedFrameLevel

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
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.ColLevel
variable {A : Type} [CommRing A] {O : Subring A} {n : ℕ}
namespace GlobalTheory.St.G.ColLevel
theorem _root_.solution {Λ : Submodule O (Fin n → A)} {m : ℕ} {S : Set (Fin n → A)} {x y : Fin n → A}
    (hx : InModL Λ m S x) (hy : InModL Λ m S y) : InModL Λ m S (x + y) := by
  obtain ⟨s, hs, z, hz, rfl⟩ := hx
  obtain ⟨s', hs', z', hz', rfl⟩ := hy
  refine ⟨s + s', Submodule.add_mem _ hs hs', z + z', Λ.add_mem hz hz', ?_⟩
  rw [smul_add]; abel
end GlobalTheory.St.G.ColLevel
