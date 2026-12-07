-- Prove2me | solution 1 for GlobalTheory.KFormsCmp.inLev_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:55:14.726282+00:00
-- url     : https://prove2.me/submissions/f279ec26-932e-4017-8307-fdf06ff86478

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_a8.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AmbientLatticeAvoidance
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_49.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecorationLiftStdLatticeReductionStatement
import Definitions.hex_8d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrimeStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimesStatement
import Definitions.hex_a4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReductionStatement
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOneStatement
import Definitions.hex_7f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOneStatement
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOneStatement
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZeroStatement
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeInterior
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeInterior
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_80.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabCardOfStabTie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData
noncomputable section
open GlobalTheory GlobalTheory.KFormsCmp
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} (T : ChainData D u μ)
namespace GlobalTheory.KFormsCmp
theorem _root_.solution (i : ℕ) (b : Option (T.L.β i)) (κ : T.SB → T.AutX i) (a : ℂ) :
    T.InLev i b κ a ↔ ∃ v : T.SB → T.X.K, (∀ P, LocB T i b P (κ P) (v P)) ∧ a = (T.s.σ₀ (∏ P, v P))⁻¹ := by
  cases b with
  | some al =>
    constructor
    · rintro ⟨r, h, rfl⟩
      exact ⟨_, fun P => ⟨r P, h P, rfl⟩, rfl⟩
    · rintro ⟨v, h, rfl⟩
      choose r h1 h2 using h
      obtain rfl := funext h2
      exact ⟨r, h1, rfl⟩
  | none =>
    constructor
    · rintro ⟨j, jx, k, h, rfl⟩
      exact ⟨_, fun P => ⟨j P, jx P, k P, h P, rfl⟩, rfl⟩
    · rintro ⟨v, h, rfl⟩
      choose j jx k h1 h2 using h
      obtain rfl := funext h2
      exact ⟨j, jx, k, h1, rfl⟩
end GlobalTheory.KFormsCmp
