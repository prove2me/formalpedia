-- Prove2me | solution 1 for GlobalTheory.CuspRep.Model.subsingleton_rank_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:57:54.747951+00:00
-- url     : https://prove2.me/submissions/5f761699-3886-4ab0-a11e-463ae2446f6a

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.Mem.Chr.CharModel
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspRep.Model
theorem _root_.solution : Subsingleton (CG E 0) := by
  have key : ∀ π : CuspSub E 0, π = CuspSub.triv E zero_le_one := fun π => by
    have hle : π.V ≤ (CuspSub.triv E (a := 0) zero_le_one).V := fun φ _ =>
      Submodule.mem_span_singleton.2 ⟨φ.1 1, Subtype.ext (funext fun g => by
        rw [Subsingleton.elim g 1]; exact mul_one _)⟩
    exact CuspSub.ext (((CuspSub.triv E zero_le_one).irred _ hle π.stable).resolve_left π.ne_bot)
  refine ⟨fun x y => ?_⟩
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  rename_i p q
  rw [key p, key q]
end GlobalTheory.CuspRep.Model
