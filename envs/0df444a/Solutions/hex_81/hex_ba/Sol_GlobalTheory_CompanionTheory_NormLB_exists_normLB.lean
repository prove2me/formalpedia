-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormLB.exists_normLB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:59:30.866637+00:00
-- url     : https://prove2.me/submissions/ef94d22e-dc91-49e3-a255-3060f3654c56

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_02.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormLineBundleDescent
import Theorems.hex_2b.hex_b6.Thm_GlobalTheory_CompanionTheory_NormLB_isLB_normLB
import Theorems.hex_a4.hex_c8.Thm_GlobalTheory_CompanionTheory_NormLB_mem_nonzeroLocus_normSec
import Theorems.hex_e5.hex_9a.Thm_GlobalTheory_CompanionTheory_NormLB_exists_chart_of_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.NormLB
theorem _root_.solution : ∀ {X Y : Scheme.{0}} (q : X ⟶ Y), IsFinite q → ∀ (N : ∀ V : Y.Opens, Γ(X, q ⁻¹ᵁ V) →* Γ(Y, V)), (∀ (V W : Y.Opens) (h : W ≤ V) (a : Γ(X, q ⁻¹ᵁ V)), (Y.presheaf.map (homOfLE h).op).hom (N V a) = N W ((X.presheaf.map (homOfLE (show q ⁻¹ᵁ W ≤ q ⁻¹ᵁ V from fun _ hx => h hx)).op).hom a)) → (∀ (V : Y.Opens) (a : Γ(X, q ⁻¹ᵁ V)) (y : Y), y ∈ V → (y ∈ Y.basicOpen (N V a) ↔ ∀ x : X, q x = y → x ∈ X.basicOpen a)) → ∀ L : LB X, L.IsLB → (∀ y : Y, ∃ W : X.Opens, (∀ x : X, q x = y → x ∈ W) ∧ ∃ t : (L.pull W.ι).Gen, t.IsGen) → ∃ L' : LB Y, L'.IsLB ∧ ∀ (n : ℕ) (s : (lbPow L n).Sec), ∃ σ : (lbPow L' n).Sec, ∀ y : Y, y ∈ nonzeroLocus σ ↔ ∀ x : X, q x = y → x ∈ nonzeroLocus s := by
  intro X Y q hq N hN hB L hL hgen
  have hcl : IsClosedMap q := q.isClosedMap
  have hc : ∀ y : Y, ∃ c : (normLB q N hL).ι, y ∈ c.1 := fun y => by
    obtain ⟨W, hW, t, ht⟩ := hgen y
    exact exists_chart_of_gen hcl hW (Frame.ofGen W t ht)
  exact ⟨normLB q N hL, isLB_normLB hN hL hc, fun n s => ⟨normSec hN hL s, mem_nonzeroLocus_normSec hN hB hL hc s⟩⟩
end GlobalTheory.CompanionTheory.NormLB
