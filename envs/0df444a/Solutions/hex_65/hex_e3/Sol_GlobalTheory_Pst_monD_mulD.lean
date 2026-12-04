-- Prove2me | solution 1 for GlobalTheory.Pst.monD_mulD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:01:39.943591+00:00
-- url     : https://prove2.me/submissions/aca5772a-634f-4a67-9cf6-449d306f733c

import Mathlib
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
import Theorems.hex_a7.hex_7d.Thm_GlobalTheory_Pst_monV_mulV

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
theorem _root_.solution (c : ↥(MaximalUnramifiedExtension l)) : monD P ρ * mulD P ρ c = mulD P ρ c * monD P ρ :=
  LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (monV_mulV P c) x.1)
end GlobalTheory.Pst
