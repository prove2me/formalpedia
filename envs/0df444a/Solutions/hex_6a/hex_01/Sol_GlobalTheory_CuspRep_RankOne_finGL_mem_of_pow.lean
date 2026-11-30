-- Prove2me | solution 1 for GlobalTheory.CuspRep.RankOne.finGL_mem_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:16:32.284058+00:00
-- url     : https://prove2.me/submissions/2d02c5c1-10cb-4982-b8b9-c49146b9fe04

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Theorems.hex_58.hex_58.Thm_GlobalTheory_CuspRep_RankOne_rt_act
import Theorems.hex_22.hex_e0.Thm_GlobalTheory_CuspRep_RankOne_scalar_of_finite
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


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
theorem _root_.solution (π : CuspSub E 1) (k : GL (Fin 1) (Af E)) {n : ℕ} (hn : 0 < n)
    (h : finGL E 1 k ^ n ∈ scal π) : finGL E 1 k ∈ scal π := by
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 π.ne_bot
  obtain ⟨c, hc⟩ := h
  set T := rt E 1 (finGL E 1 k)
  have hV : ∀ ψ ∈ π.V, T ψ ∈ π.V := π.stable (.fin k)
  have hn' : (T ^ n) φ = c • φ := by rw [← map_pow]; exact hc φ hφ
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i : Fin n => (T ^ (i : ℕ)) φ)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine scalar_of_finite π T (rt_act _) hV hφ h0 (Submodule.span ℂ (Set.range fun i : Fin n => (T ^ (i : ℕ)) φ)) fun i => ?_
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases lt_or_ge i n with hi | hi
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [pow_add, Module.End.mul_apply, hn', map_smul]
      exact Submodule.smul_mem _ _ (ih j (by omega))
end GlobalTheory.CuspRep.RankOne
