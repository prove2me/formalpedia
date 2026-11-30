-- Prove2me | solution 1 for GlobalTheory.ShapeNeg.mem_coboundaries_of_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:21:55.634413+00:00
-- url     : https://prove2.me/submissions/ba0b02eb-c533-4719-b20d-ec9cdf325bd7

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_a5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCardTorsionLevelFractionRingQuot
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_1b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnramA
import Definitions.hex_46.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardUnramifiedLevelTrivialAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.ShapeNeg
variable {O : Type} [CommRing O] {G : Type} [Group G] {M : Type} [AddCommGroup M] [Module O M]
namespace GlobalTheory.ShapeNeg
theorem _root_.solution {ρ : Representation O G M} (hρ : ∀ g m, ρ g m = m) (x : G → M) :
    x ∈ Formalism.NG.coB1 ρ ↔ x = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    funext g
    show ρ g v - v = 0
    rw [hρ, sub_self]
  · rintro rfl
    exact zero_mem _
end GlobalTheory.ShapeNeg
