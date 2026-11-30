-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.torsAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:28:33.474261+00:00
-- url     : https://prove2.me/submissions/7d7db936-ed74-4ce7-ab9f-87fb456c5eee

import Definitions.hex_ae.hex_05.Def_Formalism_WachLatticeTwists_HodgeTateChains_ProductEqXiPowerSmulOne
import Definitions.hex_8d.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbationStatement
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0
import Theorems.hex_3b.hex_e1.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_piece


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (w : ℤ_[ℓ]ˣ) (m : ℕ) (hm : 1 ≤ m) (h2 : ℓ = 2 → 2 ≤ m)
    (hw : PadicInt.valuation ((w : ℤ_[ℓ]) - 1) = m) (U : Finset ℤ) (a : ℤ) (D : FreeData ℓ)
    (hD : D.Inputs) (hP : ∀ i, (D.piece i).Inputs w U (a + i))
    (hk : ∀ i k j, i < k → k < j → ∀ x, D.i1 i k j x = 0 → ∃ t : ℕ, ((ℓ : ℤ_[ℓ]) ^ t) • x = 0) :
    ∀ n i j, j = i + n + 1 →
      TorsKilled ℓ (D.H1 i j) (∑ x ∈ Finset.Ico i j, (2 + max 1 (rI ℓ m U (a + x)))) := by
  intro n
  induction n with
  | zero =>
    intro i j hj
    subst hj
    have := piece ℓ w m hm h2 hw U (a + i) (D.H1 i (i + 1)) (D.piece i) (hP i)
    simpa using this
  | succ n ih =>
    intro i j hj x hx
    obtain ⟨t, ht⟩ := hx
    have hij : i < j := by omega
    obtain ⟨_, hex, _, _, _⟩ := hD i (i + 1) j (by omega) (by omega)
    have h0 := piece ℓ w m hm h2 hw U (a + i) (D.H1 i (i + 1)) (D.piece i) (hP i)
      (D.p1 i (i + 1) j x) ⟨t, by rw [← map_smul, ht, map_zero]⟩
    rw [← map_smul] at h0
    obtain ⟨y', hy'⟩ := (hex _).1 h0
    obtain ⟨t', ht'⟩ := hk i (i + 1) j (by omega) (by omega) (((ℓ : ℤ_[ℓ]) ^ t) • y') (by
      rw [map_smul, hy', smul_comm, ht, smul_zero])
    have h1 := ih (i + 1) j (by omega) y' ⟨t' + t, by rw [pow_add, mul_smul, ht']⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot hij, add_comm, pow_add, mul_smul, ← hy', ← map_smul, h1,
      map_zero]
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
