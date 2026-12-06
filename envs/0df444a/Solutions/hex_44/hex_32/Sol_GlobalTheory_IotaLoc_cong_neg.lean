-- Prove2me | solution 1 for GlobalTheory.IotaLoc.cong_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:42:57.534262+00:00
-- url     : https://prove2.me/submissions/8ca667bc-37c9-40c1-abc7-3ce6346e5b5f

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_50.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegersDenseLocalIntegersModGStatement
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerOneModGAtPlaceZeroElsewhereStatement
import Definitions.hex_10.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalVectorCongruentLocalOrthogonalStatement
import Definitions.hex_f8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalGlobalCongruenceLatticeTypedPlaceStatement
import Definitions.hex_de.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdentificationCompatPassesToLocalCongruence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IotaLoc
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {r : ℕ}
  (H : HermSp M V) (Λ : Submodule M.L.O V) (f f' : Fin (r + 1) → V)
namespace GlobalTheory.IotaLoc
theorem _root_.solution {v : V} (hv : Cong H Λ f f' v) : Cong H Λ f f' (-v) := by
  obtain ⟨a, ha, b, hb, c, hc, hbX, hcX, rfl⟩ := hv
  exact ⟨-a, neg_mem ha, -b, neg_mem hb, -c, neg_mem hc, neg_mem hbX, neg_mem hcX, by abel⟩
end GlobalTheory.IotaLoc
