-- Prove2me | solution 1 for GlobalTheory.Pst.monD_actD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:02:41.388528+00:00
-- url     : https://prove2.me/submissions/0463e385-2acc-41ca-9581-adf72953c2e3

import Mathlib
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
  (LL : Type) [Field LL] [Algebra ℚ_[l] LL]
  (V : Type) [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
variable {LL V}
variable {K : FinExt l} (ρ : Representation LL ↥(GK K) V)
namespace GlobalTheory.Pst
theorem _root_.solution (g : ↥(GK K)) : monD P ρ * actD P ρ g = actD P ρ g * monD P ρ :=
  LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (monV_stRep P ρ g) x)
end GlobalTheory.Pst
