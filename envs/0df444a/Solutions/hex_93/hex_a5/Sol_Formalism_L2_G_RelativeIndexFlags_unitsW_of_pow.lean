-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.unitsW_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:01:45.993517+00:00
-- url     : https://prove2.me/submissions/6c1187d8-e69b-40ae-a8b2-b602b2eb3e75

import Definitions.hex_6e.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RestGramW
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_84.hex_3a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_ChiMemSubfield
import Definitions.hex_c7.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_ColSpanMulUnit
import Theorems.hex_d9.hex_d5.Thm_Formalism_GM_DimensionMonotonicity_GlW_pow_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.L2.G.Cmp Formalism.MainNotions.G.LatticeSystems
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution {w : D.what₂.places.Pl} {r : D.what₂.LL} {N : ℕ} (hN : 0 < N) (h : r ^ N = 1) :
    D.what₂.embLL r ∈ unitsW D w := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at h
    exact zero_ne_one h
  have hr : r ∈ intW D.what₂.places w := by
    have htop : D.what₂.places.val w r ≠ ⊤ := by rw [Ne, AddValuation.top_iff]; exact hr0
    obtain ⟨a, ha⟩ : ∃ a : ℤ, D.what₂.places.val w r = (a : WithTop ℤ) := ⟨_, (WithTop.coe_untop _ htop).symm⟩
    have h1 : N • D.what₂.places.val w r = 0 := by rw [← AddValuation.map_pow, h, AddValuation.map_one]
    rw [ha, ← WithTop.coe_nsmul, WithTop.coe_eq_zero] at h1
    have ha0 : a = 0 := by
      rcases smul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hN.ne'
      · exact h2
    show (0 : WithTop ℤ) ≤ D.what₂.places.val w r
    rw [ha, ha0]
    exact le_refl _
  have hinv : r⁻¹ = r ^ (N - 1) := (eq_inv_of_mul_eq_one_left (by rw [pow_sub_one_mul hN.ne', h])).symm
  exact ⟨r, hr, by rw [hinv]; exact pow_mem hr _, rfl⟩
end Formalism.L2.G.RelativeIndexFlags
