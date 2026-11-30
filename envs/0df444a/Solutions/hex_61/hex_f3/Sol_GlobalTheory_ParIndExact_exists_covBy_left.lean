-- Prove2me | solution 1 for GlobalTheory.ParIndExact.exists_covBy_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:01:17.614497+00:00
-- url     : https://prove2.me/submissions/583a4bcd-dfa2-446d-8537-6e5d9220a206

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Theorems.hex_6c.hex_78.Thm_GlobalTheory_ParIndExact_exists_covBy_of_split
import Theorems.hex_cf.hex_b8.Thm_P2M_GlobalTheory_ParIndExact_not_isSubquotient_ind__14da5dfb6c87
import Theorems.hex_04.hex_95.Thm_GlobalTheory_ParIndExact_subsingleton_subQuot_self
import Theorems.hex_49.hex_eb.Thm_GlobalTheory_ParIndExact_tensor_subsingleton_left
import Theorems.hex_5d.hex_f4.Thm_GlobalTheory_ParIndExact_step_left
import Theorems.hex_10.hex_9d.Thm_GlobalTheory_ParIndExact_top_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel
open GlobalTheory GlobalTheory.ParIndExact
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ParIndExact
theorem _root_.solution {r t : ℕ} {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GL (Fin (r + t)) k) U)
    (A : Representation ℂ (GL (Fin r) k) V) (B : Representation ℂ (GL (Fin t) k) W)
    (hπ : π.IsIrreducible) (hA : HasFiniteLength A) (h : IsSubquotient π (prod₂ A B)) :
    ∃ S T : Subrepresentation A, T ⋖ S ∧ IsSubquotient π (prod₂ (subQuot S T) B) := by
  obtain ⟨h1, h2⟩ := (hasFiniteLength_iff_wellFounded A).1 hA
  refine exists_covBy_of_split (fun (S T : Subrepresentation A) => IsSubquotient π (prod₂ (subQuot S T) B)) ?_ ?_ ⊤ ⊥ bot_le ?_
  · intro S hS
    haveI := subsingleton_subQuot_self S
    haveI := tensor_subsingleton_left (F := ℂ)
      (V := ↥S.toSubmodule ⧸ Submodule.comap S.toSubmodule.subtype S.toSubmodule) (W := W)
    exact not_isSubquotient_ind₂ _ _ hπ hS
  · intro S₀ M₀ T₀ hTM hMS hQ
    exact step_left π A B hπ hTM hMS hQ
  · exact top_left π A B h
end GlobalTheory.ParIndExact
