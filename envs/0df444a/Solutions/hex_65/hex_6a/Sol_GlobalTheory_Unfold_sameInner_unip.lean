-- Prove2me | solution 1 for GlobalTheory.Unfold.sameInner_unip
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:24:27.802633+00:00
-- url     : https://prove2.me/submissions/217c96a6-fc76-4bef-adee-63f739457658

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_46.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_FrameReduction
import Definitions.hex_d0.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_MeasureIsomorphismAtInfinity
import Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Definitions.hex_74.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotent
import Theorems.hex_ea.hex_e9.Thm_GlobalTheory_SameInner_exists_unip
import Theorems.hex_e0.hex_ea.Thm_GlobalTheory_SameInner_isSplitRow_of_rowLat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unfold
open Formalism.L2.SG.NGData
theorem solution : ∀ (D : D7) (T : D.host.E) (F0 : FlagG (VS D) D.R.rS T) (Λa Λb : LV D) (σ : GV D),
    IsRowLat D F0 Λa → IsRowLat D F0 Λb → Adapt σ (lf D F0) (lf D F0) →
    Lsub (Formalism.HermitianLatticesTheory.gmap σ Λa) (lf D F0) = Lsub Λb (lf D F0) →
    ∃ n ∈ NRat (lf D F0), Formalism.HermitianLatticesTheory.gmap (n * σ) Λa = Λb := by
  intro D T F0 Λa Λb σ ha hb hσ hL
  have hσe : ∀ i : Fin D.R.rS, σ (F0.e i) - F0.e i ∈ F0.Xa i.val := by
    intro i
    have := hσ.2 i.castSucc
    simpa [frame, FlagG.fvec, Xflag] using this
  obtain ⟨n, h1, h2, h3, h4⟩ := GlobalTheory.SameInner.exists_unip F0 (Formalism.L2.SG.Saturated.aaS D) Λa Λb σ
    (fun x y => hσ.1 x y) hσe (GlobalTheory.SameInner.isSplitRow_of_rowLat D F0 Λa ha)
    (GlobalTheory.SameInner.isSplitRow_of_rowLat D F0 Λb hb) hL
  exact ⟨n, ⟨h1, h2, h3⟩, h4⟩
