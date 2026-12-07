-- Prove2me | solution 1 for PositivityTheory.LocInh.tiedA_grMap_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:38:22.03121+00:00
-- url     : https://prove2.me/submissions/5835d9eb-2669-4949-90e9-00bc691ab599

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
import Theorems.hex_ca.hex_eb.Thm_GroundTheory_PAdicHodge_grMap_tBdR_gal_smul
import Theorems.hex_ea.hex_86.Thm_GroundTheory_PAdicHodge_maximalIdeal_eq_span_tBdR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P}
variable (K : IntermediateField ℚ_[l] (PadicAlgCl l))
namespace PositivityTheory.LocInh
theorem _root_.solution {i : ℤ} (x : IsPerfectoidField.fil ℂ_[l] l i)
    (hx : ∀ σ : Gal(PadicAlgCl l/K),
      σ • (x : Per6.BdR l) - x ∈ IsPerfectoidField.fil ℂ_[l] l (i + 1)) :
    IsPerfectoidField.grMap maximalIdeal_eq_span_tBdR i x ∈ (cpTwistRep K i).invariants := by
  rw [ContRepresentation.mem_invariants]
  intro σ
  rw [← grMap_tBdR_gal_smul σ x, ← sub_eq_zero, ← map_sub]
  exact (IsPerfectoidField.grMap_eq_zero_iff maximalIdeal_eq_span_tBdR _).2 (hx σ)
end PositivityTheory.LocInh
