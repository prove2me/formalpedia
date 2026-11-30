-- Prove2me | solution 1 for GlobalTheory.SecRingIso.FnCorresp.exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:55:33.133048+00:00
-- url     : https://prove2.me/submissions/052d0ef2-819a-4be7-885c-9d45ba49dc17

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Theorems.hex_b0.hex_fd.Thm_GlobalTheory_SecRingIso_mem_pow
import Theorems.hex_65.hex_36.Thm_GlobalTheory_SecRingIso_exists_isQuot
import Theorems.hex_d6.hex_91.Thm_GlobalTheory_SecRingIso_PresMul_exists_pow
import Theorems.hex_01.hex_25.Thm_GlobalTheory_SecRingIso_exists_numerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}} {L : LB X} {L' : LB X'} {n m k : ℕ}
variable {θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)} {φ φ₁ φ₂ : Z ⟶ X} {ψ : Z ⟶ X'}
variable {hn : 1 ≤ n} {s : H0 L' n}
namespace GlobalTheory.SecRingIso
namespace FnCorresp
theorem _root_.solution [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) (hM : PresMul θ)
    (f : Γ(X, nonzeroLocus (θ n hn s))) : ∃ g, FnCorresp θ hn s f g := by
  obtain ⟨m, t, ht⟩ := exists_numerator hL _ f
  have hk : 1 ≤ n * (m + 1) := Nat.mul_pos hn (Nat.succ_pos m)
  obtain ⟨u, hu, hu'⟩ := hM.exists_pow hn s m _ hk rfl
  obtain ⟨t, rfl⟩ := (θ _ hk).surjective t
  obtain ⟨g, hg⟩ := exists_isQuot t u (nonzeroLocus s) fun _ hx => mem_pow hu hx
  exact ⟨g, _, hk, t, u, fun _ hx => mem_pow hu hx, fun _ hx => mem_pow hu' hx, ht _ hu', hg⟩
end FnCorresp
end GlobalTheory.SecRingIso
