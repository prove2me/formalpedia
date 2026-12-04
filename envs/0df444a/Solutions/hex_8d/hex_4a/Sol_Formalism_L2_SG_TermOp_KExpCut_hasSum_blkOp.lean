-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.KExpCut.hasSum_blkOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:02:54.436811+00:00
-- url     : https://prove2.me/submissions/025bedce-2d48-4356-8fa7-0e11fb352cb5

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
import Definitions.hex_54.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolicInhab
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_5d.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PoincareSeriesInner
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.KExpCut
open Formalism.L2.SG.TermOp
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {V V' : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V']
namespace Formalism.L2.SG.TermOp.KExpCut
theorem _root_.solution {τ : Type*} (f : τ → ι → ι' → (V' →L[ℂ] V)) (B : ι → ι' → (V' →L[ℂ] V))
    (h : ∀ ρ ρ', HasSum (fun t => f t ρ ρ') (B ρ ρ')) : HasSum (fun t => blkOp (f t)) (blkOp B) := by
  have hB : HasSum f B := Pi.hasSum.2 fun ρ => Pi.hasSum.2 fun ρ' => h ρ ρ'
  have hc : Continuous (blkOpLin (ι := ι) (ι' := ι') (V := V) (V' := V')) :=
    LinearMap.continuous_of_finiteDimensional _
  exact hB.map (blkOpLin (ι := ι) (ι' := ι') (V := V) (V' := V')) hc
end Formalism.L2.SG.TermOp.KExpCut
