-- Prove2me | solution 1 for UpperTheory.V.KH.cokerTors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:55:11.581831+00:00
-- url     : https://prove2.me/submissions/9703bdf8-3dc9-4b30-92a8-2adcec506cc2

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_d6.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_MaxIndep
import Definitions.hex_1b.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FullEnum
import Definitions.hex_70.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_IndexLe
import Definitions.hex_3e.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TorsSat
import Definitions.hex_c4.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_Transport
import Definitions.hex_58.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_CokerTors
import Theorems.hex_97.hex_8a.Thm_UpperTheory_V_KH_fullEnum
import Theorems.hex_12.hex_28.Thm_UpperTheory_V_KH_indexLe
import Theorems.hex_db.hex_7a.Thm_UpperTheory_V_KH_maxIndep
import Theorems.hex_ca.hex_18.Thm_UpperTheory_V_KH_torsSat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH
namespace UpperTheory.V.KH
theorem _root_.solution :
    ∀ (ι : Type) (A b : ℕ) (L : Set (ι →₀ ℤ)), CardLe ι A → 1 ≤ b → (∀ x ∈ L, l1 x ≤ b) →
      TorsLe ((ι →₀ ℤ) ⧸ Submodule.span ℤ L) (b ^ A) := by
  intro ι A b L hι hb hL
  obtain ⟨hfin, hA⟩ := hι
  haveI : IsAddTorsionFree (ι →₀ ℤ) :=
    Function.Injective.isAddTorsionFree (Finsupp.coeFnAddHom : (ι →₀ ℤ) →+ (ι → ℤ))
      DFunLike.coe_injective
  obtain ⟨b₀, -, hb₀L, hb₀i, hb₀⟩ := maxIndep (ι →₀ ℤ) ∅ L (Set.empty_subset _)
    (linearIndepOn_empty _ _)
  obtain ⟨b₁, h01, hb₁s, hb₁i, hb₁⟩ := maxIndep (ι →₀ ℤ) b₀
    (b₀ ∪ Set.range fun k : ι => Finsupp.single k (1 : ℤ)) Set.subset_union_left hb₀i
  obtain ⟨v, hv, hvr⟩ := fullEnum ι b₁ hb₁i fun k => hb₁ _ (Or.inr ⟨k, rfl⟩)
  have hshort : ∀ i, l1 (v i) ≤ b := by
    intro i
    have hi : v i ∈ b₁ := hvr ▸ Set.mem_range_self i
    rcases hb₁s hi with h | ⟨k, hk⟩
    · exact hL _ (hb₀L h)
    · rw [← hk]
      unfold l1
      rw [Finsupp.sum_single_index (by simp)]
      simpa using hb
  have hc := indexLe ι v b hv hshort
  have ht := torsSat (ι →₀ ℤ) ι L v _ hv (fun x hx => by
    obtain ⟨n, hn, hnx⟩ := hb₀ x hx
    refine ⟨n, hn, Submodule.span_mono ?_ hnx⟩
    rw [hvr]
    exact Set.subset_inter h01 hb₀L) hc
  exact ⟨ht.1, ht.2.trans (Nat.pow_le_pow_right hb hA)⟩
end UpperTheory.V.KH
