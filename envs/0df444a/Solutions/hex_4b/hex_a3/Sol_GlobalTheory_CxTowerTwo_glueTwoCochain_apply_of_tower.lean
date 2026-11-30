-- Prove2me | solution 1 for GlobalTheory.CxTowerTwo.glueTwoCochain_apply_of_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:21:03.47943+00:00
-- url     : https://prove2.me/submissions/d2e8006c-8fe9-4283-894a-539c19739594

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion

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
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxTowerTwo
universe u u'
variable {C : Type u} [Category.{0} C] {Q : ℕ → ObjectProperty C}
variable (hQ : ∀ m n T, m ≤ n → Q m T → Q n T) (hex : ∀ T, ∃ n, Q n T) (M : Coef C)
namespace GlobalTheory.CxTowerTwo
theorem _root_.solution (g : ∀ n, (M.res (Q n).ι).c2)
    (hc : ∀ n (T T' T'' : C) (φ : T ⟶ T') (ψ : T' ⟶ T'') (h : Q n T) (h' : Q n T') (h'' : Q n T'')
      (k : Q (n + 1) T) (k' : Q (n + 1) T') (k'' : Q (n + 1) T''),
      g (n + 1) ⟨T, k⟩ ⟨T', k'⟩ ⟨T'', k''⟩ (ObjectProperty.homMk φ) (ObjectProperty.homMk ψ) =
        g n ⟨T, h⟩ ⟨T', h'⟩ ⟨T'', h''⟩ (ObjectProperty.homMk φ) (ObjectProperty.homMk ψ))
    (m : ℕ) (T T' T'' : C) (φ : T ⟶ T') (ψ : T' ⟶ T'') (h : Q m T) (h' : Q m T') (h'' : Q m T'') :
    glue2 hQ hex M g T T' T'' φ ψ =
      g m ⟨T, h⟩ ⟨T', h'⟩ ⟨T'', h''⟩ (ObjectProperty.homMk φ) (ObjectProperty.homMk ψ) := by
  have mono : ∀ n m, n ≤ m → ∀ (T T' T'' : C) (φ : T ⟶ T') (ψ : T' ⟶ T'') (h : Q n T) (h' : Q n T')
      (h'' : Q n T'') (k : Q m T) (k' : Q m T') (k'' : Q m T''),
      g m ⟨T, k⟩ ⟨T', k'⟩ ⟨T'', k''⟩ (ObjectProperty.homMk φ) (ObjectProperty.homMk ψ) =
        g n ⟨T, h⟩ ⟨T', h'⟩ ⟨T'', h''⟩ (ObjectProperty.homMk φ) (ObjectProperty.homMk ψ) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intros; rfl
    | succ m hnm ih =>
      intro T T' T'' φ ψ h h' h'' k k' k''
      rw [hc m T T' T'' φ ψ (hQ _ _ _ hnm h) (hQ _ _ _ hnm h') (hQ _ _ _ hnm h'') k k' k'']
      exact ih T T' T'' φ ψ h h' h'' _ _ _
  have hn := (ex3 hQ hex T T' T'').choose_spec
  exact (mono _ (max (ex3 hQ hex T T' T'').choose m) (le_max_left _ _) T T' T'' φ ψ hn.1 hn.2.1 hn.2.2
    (hQ _ _ _ (le_max_right _ _) h) (hQ _ _ _ (le_max_right _ _) h')
    (hQ _ _ _ (le_max_right _ _) h'')).symm.trans
    (mono m _ (le_max_right _ _) T T' T'' φ ψ h h' h'' _ _ _)
end GlobalTheory.CxTowerTwo
