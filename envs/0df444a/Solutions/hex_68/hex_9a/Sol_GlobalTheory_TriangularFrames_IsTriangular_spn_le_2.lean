-- Prove2me | solution 2 for GlobalTheory.TriangularFrames.IsTriangular.spn_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:37:40.369467+00:00
-- url     : https://prove2.me/submissions/80dacce3-fe2e-49e0-ba14-39848e3a8db1

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCohSubDegEqSum
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.VB
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod fun_ext_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory GlobalTheory.TriangularFrames
variable {C : Scheme.{0}} {F : C.Modules} {J : Type} {T : J → C.Opens} {κ : J → Type}
  [∀ j, Fintype (κ j)] {v : ∀ j, κ j → Γ(F, T j)} {α : Type}
variable [Fintype α] {rk : α → ℕ} {e : ∀ j, α ↪ κ j}
variable {g : α → ∀ j j', Γ(C, T j ⊓ T j')}
namespace GlobalTheory.TriangularFrames
namespace IsTriangular
theorem _root_.solution (H : IsTriangular v rk e g) {S : Finset α}
    (hS : ∀ a ∈ S, ∀ b, rk b < rk a → b ∈ S) (j j' : J) {V : C.Opens}
    (h : V ≤ T j) (h' : V ≤ T j') : spn v e S j' h' ≤ spn v e S j h := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨cf, -, h2, h3⟩ := H.res j j' a h h'
  change resM F h' (v j' (e j' a)) ∈ spn v e S j h
  rw [h3]
  refine Submodule.sum_mem _ fun b _ => ?_
  by_cases hb : b = a ∨ rk b < rk a
  · have hbS : b ∈ S := hb.elim (fun hba => hba ▸ ha) (hS a ha b)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hbS, rfl⟩)
  · push_neg at hb
    rw [h2 b hb.1 hb.2, zero_smul]
    exact zero_mem _
end IsTriangular
end GlobalTheory.TriangularFrames
