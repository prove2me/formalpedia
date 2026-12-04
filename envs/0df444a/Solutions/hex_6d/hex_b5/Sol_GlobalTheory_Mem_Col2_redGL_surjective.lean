-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.redGL_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:31:24.976712+00:00
-- url     : https://prove2.me/submissions/0e4147d1-93c3-4085-a874-f9f5f7d4838b

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Theorems.hex_c4.hex_3e.Thm_GlobalTheory_Mem_Col2_exists_redGL_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ}
variable {Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) : Function.Surjective (redGL (E := E) n P) := by
  intro A
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, Units.ext (Matrix.ext fun i _ => i.elim0)⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  classical
  obtain ⟨k, hk⟩ := exists_redGL_eq (n := n) (Q := {P})
    (Function.update 1 ⟨P, Finset.mem_singleton_self P⟩ A) ⟨P, Finset.mem_singleton_self P⟩
  rw [Function.update_self] at hk
  exact ⟨k, hk⟩
end GlobalTheory.Mem.Col2
