-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_MT_of_marked
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:12:06.174138+00:00
-- url     : https://prove2.me/submissions/ac84cb79-a895-48d9-8396-d2f0cf9a3e31

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_8a.hex_6c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_cu
import Theorems.hex_2a.hex_ae.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_top_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' : ℕ} [NeZero n']
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (TT : Finset (Fin n')) (r u : ℕ) (hn : Even n') (s : ℕ) (hs : s < n' / ((6 * r + 1) * u))
    (hM : Formalism.G0.Marked (TT.map Fin.valEmbedding) r u s) (q : ℤ) :
    bf_MT TT r u ((n' : ℤ) * q + (s : ℤ) * (((6 * r + 1 : ℕ) : ℤ) * u)) := by
  intro c h1 h2
  obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := ⟨c - 1, by omega⟩
  have hsn : (s + 1) * ((6 * r + 1) * u) ≤ n' :=
    le_trans (Nat.mul_le_mul_right _ hs) (Nat.div_mul_le_self _ _)
  have hsn' : (s : ℤ) * (((6 * r + 1 : ℕ) : ℤ) * u) + ((6 * r + 1 : ℕ) : ℤ) * u ≤ n' := by
    have := (Nat.cast_le (α := ℤ)).2 hsn
    push_cast at this ⊢
    linarith
  have hcu := bf_cu h2 u
  have hcast : ((c0 + 1 : ℕ) : ℤ) * u = (c0 : ℤ) * u + u := by push_cast; ring
  have hs0 : (0 : ℤ) ≤ (s : ℤ) * (((6 * r + 1 : ℕ) : ℤ) * u) := by positivity
  have hc0 : (0 : ℤ) ≤ (c0 : ℤ) * u := by positivity

  have hfold : ∀ y : ℤ, (n' : ℤ) * q + (s : ℤ) * (((6 * r + 1 : ℕ) : ℤ) * u) + ((c0 + 1 : ℕ) : ℤ) * u - u ≤ y →
      y < (n' : ℤ) * q + (s : ℤ) * (((6 * r + 1 : ℕ) : ℤ) * u) + ((c0 + 1 : ℕ) : ℤ) * u →
      ∃ z : ℕ, y = (n' : ℤ) * q + z ∧ z < n' ∧ z ∈ Formalism.G0.cell r u s (c0 + 1) := by
    intro y lo hi
    rw [hcast] at lo
    have hz0 : 0 ≤ y - (n' : ℤ) * q := by linarith
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le hz0
    refine ⟨z, by linarith, ?_, ?_⟩
    · have : (z : ℤ) < n' := by linarith
      exact_mod_cast this
    · unfold Formalism.G0.cell
      rw [mem_Ico, Nat.add_sub_cancel]
      constructor
      · have : ((s * ((6 * r + 1) * u) + c0 * u : ℕ) : ℤ) ≤ (z : ℤ) := by
          push_cast
          push_cast at lo
          linarith
        exact_mod_cast this
      · have : (z : ℤ) < ((s * ((6 * r + 1) * u) + (c0 + 1) * u : ℕ) : ℤ) := by
          push_cast
          push_cast at hi
          linarith
        exact_mod_cast this
  refine ⟨?_, ?_⟩
  · intro ho y lo hi hy
    obtain ⟨z, hyz, hzn, hzc⟩ := hfold y lo hi
    have hzT := (bf_top_iff TT y q z hyz hzn).1 hy
    have hemp := (hM (c0 + 1) h1 h2).1 ho
    have : z ∈ TT.map Fin.valEmbedding ∩ Formalism.G0.cell r u s (c0 + 1) := mem_inter.2 ⟨hzT, hzc⟩
    rw [hemp] at this
    exact absurd this (notMem_empty _)
  · intro he
    obtain ⟨x, hx, hxe⟩ := (hM (c0 + 1) h1 h2).2 he
    have hxm : x ∈ TT.map Fin.valEmbedding ∩ Formalism.G0.cell r u s (c0 + 1) := by rw [hx]; exact mem_singleton_self x
    obtain ⟨hxT, hxc⟩ := mem_inter.1 hxm
    unfold Formalism.G0.cell at hxc
    rw [mem_Ico, Nat.add_sub_cancel] at hxc
    have hlo : ((s * ((6 * r + 1) * u) + c0 * u : ℕ) : ℤ) ≤ (x : ℤ) := by exact_mod_cast hxc.1
    have hhi : (x : ℤ) < ((s * ((6 * r + 1) * u) + (c0 + 1) * u : ℕ) : ℤ) := by exact_mod_cast hxc.2
    have hxn : x < n' := by
      obtain ⟨a, _, hav⟩ := mem_map.1 hxT
      rw [← hav]; exact a.2
    refine ⟨(n' : ℤ) * q + x, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hcast]
      push_cast at hlo ⊢
      linarith
    · push_cast at hhi ⊢
      linarith
    · exact (bf_top_iff TT _ q x rfl hxn).2 hxT
    · exact Even.add (Even.mul_right ((Int.even_coe_nat n').2 hn) q) ((Int.even_coe_nat x).2 hxe)
    · intro y lo hi hy
      obtain ⟨z, hyz, hzn, hzc⟩ := hfold y lo hi
      have hzT := (bf_top_iff TT y q z hyz hzn).1 hy
      have : z ∈ TT.map Fin.valEmbedding ∩ Formalism.G0.cell r u s (c0 + 1) := mem_inter.2 ⟨hzT, hzc⟩
      rw [hx, mem_singleton] at this
      rw [hyz, this]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
