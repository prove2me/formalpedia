-- Prove2me | solution 1 for GlobalTheory.T.admissible_unitary_conjugate_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:24:18.69169+00:00
-- url     : https://prove2.me/submissions/840cef1e-f321-465b-9638-5e2e49398f11

import Mathlib
import Definitions.hex_06.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleUnitaryConjugateDual
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_83.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleUnitaryConjugateDualStatement
import Theorems.hex_9f.hex_f3.Thm_GlobalTheory_SmoothRiesz_exists_conj_smoothDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU GlobalTheory.LFun
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G), IsOpen (K : Set G) → IsCompact (K : Set G) → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V), IsAdmissible ρ → GlobalTheory.LGrp.IsUnitarisable ρ → ∃ φ : V →ₛₗ[starRingEnd ℂ] smoothPart ρ.dual, Function.Bijective φ ∧ ∀ g x, φ (ρ g x) = GlobalTheory.LGrp.smoothDual ρ g (φ x) := by
  first | exact @GlobalTheory.SmoothRiesz.exists_conj_smoothDual | exact GlobalTheory.SmoothRiesz.exists_conj_smoothDual | (intros; apply GlobalTheory.SmoothRiesz.exists_conj_smoothDual <;> assumption)
end _root_.GlobalTheory.T
