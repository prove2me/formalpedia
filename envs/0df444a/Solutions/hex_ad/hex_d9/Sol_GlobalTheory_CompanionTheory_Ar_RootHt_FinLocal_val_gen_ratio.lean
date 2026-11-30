-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal.val_gen_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:39:03.371236+00:00
-- url     : https://prove2.me/submissions/9d04896c-3373-4b84-8a9c-7bf6e1e40a6e

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_78.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedSandwichDegreeBoundStatement
import Definitions.hex_8f.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionalSpecializesStatement
import Definitions.hex_75.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelLocalizationAtPrimeStatement
import Definitions.hex_2c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordValuationBoundLocalStatement
import Definitions.hex_5d.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundCharZero
import Theorems.hex_71.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_val_mul
import Theorems.hex_4c.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_val_natCast
import Theorems.hex_8f.hex_ce.Thm_P2M_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_val_inv__63579a0e7ad0
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {K : Type} [Fintype K] {J : K → Type}
  [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω} {L : Type} [Field L]
namespace GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
theorem _root_.solution {z : Sp L ⟶ X} {w : (Σ k, J k) → L} (hw : CoordsAt ξ y z w) (hz : genPt ξ ⤳ centre z)
    (a : K → ℤ) {e₀ : Ω} (he₀ : e₀ ≠ 0) (c c₀ : (k : K) → J k) (hc : ∀ k, w ⟨k, c k⟩ ≠ 0)
    (hc₀ : ∀ k, w ⟨k, c₀ k⟩ ≠ 0) :
    ValAt ξ z (gen y a e₀ c / gen y a e₀ c₀) (∏ k, (w ⟨k, c k⟩ / w ⟨k, c₀ k⟩) ^ a k) := by
  have h1 : ∀ k, y ⟨k, c₀ k⟩ ≠ 0 := fun k => (hw.2 k (c₀ k) (isUnit_iff_ne_zero.2 (hc₀ k))).1
  have h2 : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => (hw.2 k (c k) (isUnit_iff_ne_zero.2 (hc k))).1
  have h3 : ∀ k, ValAt ξ z (y ⟨k, c k⟩ / y ⟨k, c₀ k⟩) (w ⟨k, c k⟩ / w ⟨k, c₀ k⟩) := fun k => by
    obtain ⟨r, hr, e⟩ := (hw.2 k (c₀ k) (isUnit_iff_ne_zero.2 (hc₀ k))).2 (c k)
    rwa [e, mul_div_cancel_right₀ _ (hc₀ k)]
  have h4 : ∀ (k) (n : ℤ), ValAt ξ z ((y ⟨k, c k⟩ / y ⟨k, c₀ k⟩) ^ n) ((w ⟨k, c k⟩ / w ⟨k, c₀ k⟩) ^ n) := fun k n => by
    have hr : w ⟨k, c k⟩ / w ⟨k, c₀ k⟩ ≠ 0 := div_ne_zero (hc k) (hc₀ k)
    have pw : ∀ (a : Ω) (r : L), ValAt ξ z a r → ∀ n : ℕ, ValAt ξ z (a ^ n) (r ^ n) := fun a r h n => by
      induction n with
      | zero => simpa using val_natCast hz 1
      | succ n ih => rw [pow_succ, pow_succ]; exact val_mul ih h
    rcases n with n | n
    · simpa using pw _ _ (h3 k) n
    · rw [zpow_negSucc, zpow_negSucc]
      exact val_inv₀ (pw _ _ (h3 k) _) (pow_ne_zero _ hr)
  have h5 : gen y a e₀ c / gen y a e₀ c₀ = ∏ k, (y ⟨k, c k⟩ / y ⟨k, c₀ k⟩) ^ a k := by
    unfold gen
    rw [mul_div_mul_right _ _ he₀, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k _ => (div_zpow _ _ _).symm
  rw [h5]
  have pr : ∀ s : Finset K, ValAt ξ z (∏ k ∈ s, (y ⟨k, c k⟩ / y ⟨k, c₀ k⟩) ^ a k)
      (∏ k ∈ s, (w ⟨k, c k⟩ / w ⟨k, c₀ k⟩) ^ a k) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using val_natCast hz 1
    | insert k s hk ih => rw [Finset.prod_insert hk, Finset.prod_insert hk]; exact val_mul (h4 k _) ih
  exact pr _
end GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
