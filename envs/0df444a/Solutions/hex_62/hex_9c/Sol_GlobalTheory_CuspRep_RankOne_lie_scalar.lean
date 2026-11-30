-- Prove2me | solution 1 for GlobalTheory.CuspRep.RankOne.lie_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:40:27.162713+00:00
-- url     : https://prove2.me/submissions/82641bc7-2f45-4b7e-9800-9a90179ebf38

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Theorems.hex_10.hex_a4.Thm_GlobalTheory_CuspRep_RankOne_lie_act
import Theorems.hex_22.hex_e0.Thm_GlobalTheory_CuspRep_RankOne_scalar_of_finite
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_CuspRep_RankOne_lie_mem_Zalg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.RankOne
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CuspRep.RankOne
theorem _root_.solution (π : CuspSub E 1) (X : Lie E 1) : ∃ c : ℂ, ∀ ψ ∈ π.V, lie E 1 X ψ = c • ψ := by
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 π.ne_bot
  have := (π.cusp φ hφ).1.zfin
  exact scalar_of_finite π _ (lie_act X) (π.stable (.lie X)) hφ h0
    (Submodule.span ℂ ((fun z : Module.End ℂ (Sm E 1) => z φ) '' Zalg E 1)) fun i =>
      Submodule.subset_span ⟨_, pow_mem (lie_mem_Zalg X) i, rfl⟩
end GlobalTheory.CuspRep.RankOne
