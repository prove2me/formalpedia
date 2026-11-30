-- Prove2me | solution 1 for Eden.isGreatest_selected_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:41:41.796413+00:00
-- url     : https://prove2.me/submissions/486191fe-72a3-4053-ba13-bb7dd47a09d2

import Definitions.hex_df.hex_b8.Def_Eden_Sorting
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Hom.PowersetCard
import Definitions.hex_63.hex_92.Def_Eden_SelectedSums
import Theorems.hex_42.hex_4c.Thm_Eden_exists_equiv_of_multiset_eq
import Theorems.hex_68.hex_43.Thm_Eden_sum_antitone_embedding_le
import Theorems.hex_43.hex_df.Thm_Eden_amplitudeSq_at_zero
import Theorems.hex_38.hex_66.Thm_Eden_amplitudeSq_zero_time
import Theorems.hex_04.hex_e7.Thm_Eden_blockRotation_apply
import Theorems.hex_ce.hex_a1.Thm_Eden_diagonalLinear_apply
import Theorems.hex_91.hex_f6.Thm_Eden_evolution_zero_time
import Theorems.hex_35.hex_2d.Thm_Eden_planarAmplitude_zero_time
import Theorems.hex_43.hex_fa.Thm_Eden_planarX_origin
import Theorems.hex_30.hex_89.Thm_Eden_planarX_zero_time
import Theorems.hex_67.hex_15.Thm_Eden_planarY_origin
import Theorems.hex_b6.hex_92.Thm_Eden_planarY_zero_time
import Theorems.hex_2c.hex_0d.Thm_Eden_radialAmplitude_zero_time
import Theorems.hex_16.hex_48.Thm_Eden_radialDiscriminant_at_two
import Theorems.hex_d7.hex_12.Thm_Eden_radialDiscriminant_at_zero
import Theorems.hex_2c.hex_e1.Thm_Eden_radialDiscriminant_zero_time
import Theorems.hex_4f.hex_a4.Thm_Eden_squaredRadiusEvolution_at_one
import Theorems.hex_3f.hex_44.Thm_Eden_squaredRadiusEvolution_at_two
import Theorems.hex_0a.hex_3b.Thm_Eden_squaredRadiusEvolution_at_zero
import Theorems.hex_d0.hex_b4.Thm_Eden_squaredRadiusEvolution_zero_time
attribute [local simp] Eden.amplitudeSq_at_zero
attribute [local simp] Eden.amplitudeSq_zero_time
attribute [local simp] Eden.blockRotation_apply
attribute [local simp] Eden.diagonalLinear_apply
attribute [local simp] Eden.evolution_zero_time
attribute [local simp] Eden.planarAmplitude_zero_time
attribute [local simp] Eden.planarX_origin
attribute [local simp] Eden.planarX_zero_time
attribute [local simp] Eden.planarY_origin
attribute [local simp] Eden.planarY_zero_time
attribute [local simp] Eden.radialAmplitude_zero_time
attribute [local simp] Eden.radialDiscriminant_at_two
attribute [local simp] Eden.radialDiscriminant_at_zero
attribute [local simp] Eden.radialDiscriminant_zero_time
attribute [local simp] Eden.squaredRadiusEvolution_at_one
attribute [local simp] Eden.squaredRadiusEvolution_at_two
attribute [local simp] Eden.squaredRadiusEvolution_at_zero
attribute [local simp] Eden.squaredRadiusEvolution_zero_time



set_option autoImplicit true
noncomputable section
open Eden
namespace Eden
theorem _root_.solution {k n : ℕ} (hk : k ≤ n) {a b : Fin n → ℝ}
    (ha : Antitone a) (hm : Finset.univ.val.map a = Finset.univ.val.map b) :
    IsGreatest {r : ℝ | ∃ s : Set.powersetCard (Fin n) k, r = ∑ j ∈ s.val, b j}
      (∑ i : Fin k, a (Fin.castLE hk i)) := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_of_multiset_eq hm
  constructor
  · let f : Fin k ↪ Fin n := (Fin.castLEEmb hk).trans e.toEmbedding
    let s := Finset.univ.image f
    have hs : s.card = k := by simp [s, Finset.card_image_of_injective _ f.injective]
    refine ⟨⟨s, hs⟩, ?_⟩
    change (∑ i : Fin k, a (Fin.castLE hk i)) = ∑ j ∈ s, b j
    simp [s, Finset.sum_image, f.injective.injOn, f, he]
  · rintro r ⟨s, rfl⟩
    let f : Fin k ↪ Fin n := (Set.powersetCard.ofFinEmbEquiv.symm s).toEmbedding
    have hsum : (∑ j ∈ s.val, b j) = ∑ i : Fin k, b (f i) := by
      change (∑ j ∈ s.val, b j) = ∑ i : Fin k, b (s.val.orderEmbOfFin s.property i)
      conv_lhs => rw [← Finset.image_orderEmbOfFin_univ s.val s.property]
      rw [Finset.sum_image (fun _ _ _ _ h => (s.val.orderEmbOfFin s.property).injective h)]
    rw [hsum]
    have he' (j : Fin n) : b j = a (e.symm j) := by simpa using he (e.symm j)
    simp_rw [he']
    exact sum_antitone_embedding_le hk ha (f.trans e.symm.toEmbedding)
end Eden
