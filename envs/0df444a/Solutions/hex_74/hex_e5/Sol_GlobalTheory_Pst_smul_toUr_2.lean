-- Prove2me | solution 2 for GlobalTheory.Pst.smul_toUr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:20:44.86061+00:00
-- url     : https://prove2.me/submissions/7458775e-f90e-46a5-a8a5-6d14e5f241af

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
theorem solution (c : ↥(MaximalUnramifiedExtension l)) (x : ↥(Dpst P ρ)) : c • toUr P ρ x = toUr P ρ (mulD P ρ c x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
