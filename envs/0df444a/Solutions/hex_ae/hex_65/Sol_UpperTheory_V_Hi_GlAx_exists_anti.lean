-- Prove2me | solution 1 for UpperTheory.V.Hi.GlAx.exists_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:41:05.005563+00:00
-- url     : https://prove2.me/submissions/bc6cd815-3f51-4554-b06b-0ae03215d657

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.GlAx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace UpperTheory.V.Hi.GlAx
theorem _root_.solution (o : Fin n → ℤ) : ∃ m : ℕ, Antitone fun i : Fin n => m * ((n : ℤ) - 1 - (i : ℕ)) + o i := by
  obtain ⟨m, hm⟩ := (Set.finite_range fun p : Fin n × Fin n => (o p.1 - o p.2).natAbs).bddAbove
  refine ⟨m, fun i j hij => ?_⟩
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  have h1 : (o i - o j).natAbs ≤ m := hm ⟨(i, j), rfl⟩
  have h2 : ((i : ℕ) : ℤ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
  have h3 : o j - o i ≤ m := by omega
  change (m : ℤ) * _ + _ ≤ m * _ + _
  nlinarith [mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg m)]
end UpperTheory.V.Hi.GlAx
