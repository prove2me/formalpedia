-- Prove2me | solution 1 for NetworkSumSecure.Solvability.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T22:42:50.464389+00:00
-- url     : https://prove2.me/submissions/8028eca2-6da1-4d01-acff-ca6c9600fbe0

import Mathlib
import Definitions.hex_bc.hex_74.Def_NetworkSumSecure_Solvability_algebra

section
namespace NetworkSumSecure.Solvability

namespace Dev.A1

theorem dir {E U F : Type} [Field F] [Fintype F] [Fintype U]
    (z : U → ℕ) (G : E → Coord z → F) (W : Finset E)
    (htarget : target (F := F) z ∉ columnSpan G W)
    (y : W → F) (a b : F) :
    (affineIntersection G W a y).Nonempty →
      (affineIntersection G W b y).Nonempty := by
  classical
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_notMem htarget
  have hker : ∀ e : W, f (G e.val) = 0 := fun e =>
    hle (Submodule.subset_span ⟨e, rfl⟩)
  set w : Coord z → F := fun c => f (Pi.single c 1) with hw
  have hrep : ∀ v : Coord z → F, f v = ∑ c, w c * v c := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul, hw]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm]
  have hs : ∑ i, w ⟨i, none⟩ ≠ 0 := by
    intro h0
    apply hf0
    rw [hrep, Fintype.sum_sigma]
    simpa [target, Fintype.sum_option] using h0
  set s := ∑ i, w ⟨i, none⟩ with hsdef
  set m0 : U → F := fun i => w ⟨i, none⟩ / s with hm0
  have hm0sum : ∑ i, m0 i = 1 := by
    simp only [hm0, ← Finset.sum_div]; exact div_self hs
  -- the key-row vector
  set k0 : W → F := ∑ c : (i : U) × Fin (z i),
      (-(w ⟨c.1, some c.2⟩ / s)) • (fun e : W => appendixColumn (G e.val) (Sum.inr c)) with hk0
  have hk0mem : k0 ∈ keyRowSpan G W := by
    refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  have hL : ∀ e : W, ∑ i, m0 i * appendixColumn (G e.val) (Sum.inl i) = k0 e := by
    intro e
    have h := hker e
    rw [hrep, Fintype.sum_sigma] at h
    simp only [Fintype.sum_option] at h
    simp only [hk0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hm0, appendixColumn,
      appendixEquiv, Equiv.coe_fn_symm_mk]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_add_distrib] at h
    have hA := eq_neg_of_add_eq_zero_left h
    have h1 : (∑ i, w ⟨i, none⟩ / s * G e.val ⟨i, none⟩) =
        (∑ i, w ⟨i, none⟩ * G e.val ⟨i, none⟩) / s := by
      rw [Finset.sum_div]; simp [div_mul_eq_mul_div]
    rw [h1, hA]
    simp only [neg_mul, div_mul_eq_mul_div, Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
  rintro ⟨v, ⟨m, hm, hv⟩, hvy⟩
  refine ⟨v + (b - a) • k0, ⟨fun i => m i + (b - a) * m0 i, ?_, ?_⟩, ?_⟩
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hm0sum, hm]
  · intro e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, hL e]
    rw [← hv e]
  · simpa using Submodule.add_mem _ hvy (Submodule.smul_mem _ _ hk0mem) |> fun h => by
      simpa [add_sub_right_comm] using h

end Dev.A1

theorem chk_lemma_A_1 {E U F : Type} [Field F] [Fintype F] [Fintype U]
    (z : U → ℕ) (G : E → Coord z → F) (W : Finset E)
    (htarget : target (F := F) z ∉ columnSpan G W)
    (y : W → F) (a b : F) :
    (affineIntersection G W a y).Nonempty ↔
      (affineIntersection G W b y).Nonempty :=
  ⟨Dev.A1.dir z G W htarget y a b, Dev.A1.dir z G W htarget y b a⟩

end NetworkSumSecure.Solvability
end

theorem solution : type_of% @NetworkSumSecure.Solvability.chk_lemma_A_1 := @NetworkSumSecure.Solvability.chk_lemma_A_1
