-- Prove2me | solution 1 for P2M_GlobalTheory_Proof_exists_semisimplification__glue_apply_caeab1e7f1d8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:41:03.710508+00:00
-- url     : https://prove2.me/submissions/199eaf06-0fc6-4d51-8513-939622da8c3f

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.exists_semisimplification'
variable {k Γ : Type} [Field k] [Group Γ] {V : Type} [AddCommGroup V] [Module k V]
namespace GlobalTheory.Proof.exists_semisimplification'
theorem _root_.solution (ρ s : Representation k Γ V) (U : Submodule k V) (p : V →ₗ[k] V) (hp : ∀ v, p v ∈ U)
    (hpU : ∀ u ∈ U, p u = u) (hρ : Stable ρ U) (hs : Stable s U) (g : Γ) (v : V) :
    glue ρ s U p hp hpU hρ hs g v = s g (p v) + (ρ g (v - p v) - p (ρ g (v - p v))) := rfl
end GlobalTheory.Proof.exists_semisimplification'
