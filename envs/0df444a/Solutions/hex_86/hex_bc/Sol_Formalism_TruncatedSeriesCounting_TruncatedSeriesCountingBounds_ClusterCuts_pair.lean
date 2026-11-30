-- Prove2me | solution 1 for Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts.pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:13:52.929236+00:00
-- url     : https://prove2.me/submissions/620fda6d-204c-400a-99f2-e00a6d820286

import Definitions.hex_7f.hex_b2.Def_Formalism_TruncatedSeriesCounting_PowMemSpanOfMemSpanLinearDistinguished
import Definitions.hex_33.hex_e3.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_CutsExist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds
open Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts
variable (j : ℕ) (th : ℤ → Prop) [DecidablePred th]
variable {j th}
namespace Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts
theorem _root_.solution (hC : ClustersZ j th) {f g : ℤ} (hf : th f) (hg : th g) (hfg : f < g)
    (hgf : g ≤ f + j) :
    (∀ i : ℤ, f < i → i < g → ¬ th i) ∧ (∀ i : ℤ, g < i → i ≤ g + j → ¬ th i) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = g - f := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have hgk : g - (k : ℤ) = f := by omega
  rcases hC g hg with h1 | ⟨d, hd1, hdj, _hgd, hrest⟩
  · exact absurd (by rw [hgk]; exact hf) (h1 k (by omega) (by omega))
  have hkd : k = d := by
    by_contra hne
    exact hrest k (by omega) (by omega) hne (by rw [hgk]; exact hf)
  constructor
  · intro i hi1 hi2 hi
    obtain ⟨k', hk'⟩ : ∃ k' : ℕ, (k' : ℤ) = g - i := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    exact hrest k' (by omega) (by omega) (by omega) (by rw [show g - (k' : ℤ) = i by omega]; exact hi)
  · intro h hh1 hh2 hh
    obtain ⟨k'', hk''⟩ : ∃ k'' : ℕ, (k'' : ℤ) = h - g := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    have hhk : h - (k'' : ℤ) = g := by omega
    rcases hC h hh with h1' | ⟨d', hd1', hdj', _hhd, hrest'⟩
    · exact h1' k'' (by omega) (by omega) (by rw [hhk]; exact hg)
    have hkd' : k'' = d' := by
      by_contra hne
      exact hrest' k'' (by omega) (by omega) hne (by rw [hhk]; exact hg)
    obtain ⟨k3, hk3⟩ : ∃ k3 : ℕ, (k3 : ℤ) = h - f := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    exact hrest' k3 (by omega) (by omega) (by omega) (by rw [show h - (k3 : ℤ) = f by omega]; exact hf)
end Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts
