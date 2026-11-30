-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_orbit_next
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:43:28.121316+00:00
-- url     : https://prove2.me/submissions/1f7afacc-6fcc-423b-ac66-cb4429ec903b

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_c7.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_val
import Theorems.hex_2f.hex_a6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_even
import Theorems.hex_54.hex_6e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_goodU_pos
import Theorems.hex_ed.hex_48.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_unfold_card
import Theorems.hex_60.hex_83.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_core_hyps
import Theorems.hex_17.hex_a8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_toNat_lt
import Theorems.hex_75.hex_01.Thm_Formalism_GrowthSums_Top_nextEvenTop
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (L₂ K r : ℕ) (de h x : ℝ) (hn : Even n')
    (hr : 1 ≤ r) (hde : 0 < de) (h3 : 3 * goodG' r de h x ≤ n') (hg : IsGoodOrbit n' TT L₂ K r de h x)
    (y z : ℤ) (_hyz : y < z) (_hy : posOf n' y ∈ TT) (_hye : Even y) (_hz : posOf n' z ∈ TT) (_hze : Even z)
    (hno : ∀ t : ℤ, y < t → t < z → ¬ (posOf n' t ∈ TT ∧ Even t)) :
    z - y ≤ goodG' r de h x ∧ ((Finset.Ioo y z).filter fun t => posOf n' t ∈ TT).card ≤ orbitWindowCount r de h x := by
  obtain ⟨c1, c2, c3⟩ := bd_core_hyps TT r de h x h3
  obtain ⟨Dd, hD, hT, hE⟩ := Formalism.GrowthSums.Top.nextEvenTop n' (TT.map Fin.valEmbedding) L₂ K r (goodU de) (orbitSmallMultiplicity r h x)
    (goodG' r de h x) (orbitWindowCount r de h x) hr (bd_goodU_pos hde) c1 c2 c3 hg (posOf n' y).val (posOf n' y).isLt
  obtain ⟨hD1, hD2⟩ := Finset.mem_Icc.mp hD
  have hval : (posOf n' (y + Dd)).val = ((posOf n' y).val + Dd) % n' := by
    have e1 := posOf_val n' (y + Dd)
    have e2 := posOf_val n' y
    have : (((posOf n' y).val + Dd) % n' : ℕ) = ((y + Dd) % (n' : ℤ)) := by
      push_cast
      rw [e2, Int.emod_add_emod]
    exact_mod_cast e1.trans this.symm
  have hle : z ≤ y + Dd := by
    by_contra hlt
    refine hno (y + Dd) (by omega) (by omega) ⟨?_, ?_⟩
    · obtain ⟨b, hb, hbe⟩ := Finset.mem_map.mp hT
      have : b = posOf n' (y + Dd) := Fin.ext (by rw [hval]; exact hbe)
      exact this ▸ hb
    · rw [← posOf_even hn, hval]; exact hE
  have hG : z - y ≤ goodG' r de h x := by
    have : (Dd : ℤ) ≤ goodG' r de h x := by exact_mod_cast hD2
    omega
  refine ⟨hG, ?_⟩
  calc ((Finset.Ioo y z).filter fun t => posOf n' t ∈ TT).card
      ≤ ((Finset.Ico (y + 1) (y + 1 + (goodG' r de h x : ℕ))).filter fun t => posOf n' t ∈ TT).card := by
        apply Finset.card_le_card
        apply Finset.filter_subset_filter
        intro t ht
        rw [Finset.mem_Ioo] at ht
        rw [Finset.mem_Ico]
        omega
    _ ≤ _ := bd_unfold_card TT (y + 1) _ (by omega)
    _ ≤ orbitWindowCount r de h x := hg.2.2 _ (bd_toNat_lt (y + 1))
end Formalism.MainNotions.G.WittFrameLocaliserOrders
