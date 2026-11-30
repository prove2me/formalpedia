-- Prove2me | solution 1 for GlobalTheory.SelDetLength.mem_H1ur_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:59.448934+00:00
-- url     : https://prove2.me/submissions/1c1a22cd-c563-419e-8cef-7a5995a56e60

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_2f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthKerMatActKmodEqAddValDet
import Definitions.hex_af.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RestrictionH1MemBlochKato
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedSelmerLengthsEqDeterminantValuation
import Theorems.hex_72.hex_83.Thm_GlobalTheory_SelDetLength_trH_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.SelDetLength
variable {Λ O G M : Type} [CommRing Λ] [CommRing O] [Group G] [TopologicalSpace G] [AddCommGroup M] [Module Λ M]
  [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul Λ M] [ContinuousConstSMul O M]
  (ρ : Representation Λ G M) (ρ' : Representation O G M) (h : ∀ g m, ρ g m = ρ' g m)
namespace GlobalTheory.SelDetLength
theorem _root_.solution (J : Subgroup G) (x : H1 ρ) : x ∈ H1ur ρ J ↔ trH ρ ρ' h x ∈ H1ur ρ' J := by
  have hJ : Continuous J.subtype := continuous_subtype_val
  change resH1 ρ J.subtype hJ x = 0 ↔ resH1 ρ' J.subtype hJ (trH ρ ρ' h x) = 0
  rw [← trH_res, AddEquiv.map_eq_zero_iff]
end GlobalTheory.SelDetLength
