-- Prove2me | solution 1 for StengelZeroSum.relaxation_least_eq
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:15.903307+00:00
-- url     : https://prove2.me/submissions/d76974d3-8fce-4c4a-9dec-a75b6e59de88

import Mathlib
import Definitions.hex_3b.hex_a5.Def_StengelZeroSum_C57
import Definitions.hex_81.hex_14.Def_StengelZeroSum_d57
import Definitions.hex_98.hex_63.Def_StengelZeroSum_IsMin58
import Definitions.hex_b8.hex_cf.Def_StengelZeroSum_Feasible53

open Matrix StengelZeroSum

private theorem positive_coordinates {ι : Type} [Fintype ι]
    (f : ((ι → ℝ) × ℝ) →L[ℝ] ℝ) (hf : ∀ v, 0 ≤ v → 0 ≤ f v) :
    ∃ (p : ι → ℝ) (t : ℝ), 0 ≤ p ∧ 0 ≤ t ∧
      ∀ (x : ι → ℝ) (r : ℝ), f (x, r) = x ⬝ᵥ p + r * t := by
  classical
  let e : ι → (ι → ℝ) × ℝ := fun i => (Pi.single i 1, 0)
  let u : (ι → ℝ) × ℝ := (0, 1)
  refine ⟨fun i => f (e i), f u, fun i => hf _ ?_, hf _ ?_, ?_⟩
  · exact ⟨Pi.single_nonneg.mpr zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  intro x r
  have h : (x, r) = (∑ i, x i • e i) + r • u := by
    ext j <;> simp [e, u, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [h, map_add, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]

-- Strict slack in the first block at a positive level suffices to impose the gap bound too.
private theorem complete_relaxation {ι : Type} [Fintype ι]
    (C : Matrix ι ι ℝ) (hC : Cᵀ = -C) (d z : ι → ℝ) (hz : 0 ≤ z)
    (s : ℝ) (hs : 0 < s) (hstrict : ∀ i, (C *ᵥ z) i < d i + s) :
    ∃ x, Feasible58 C d x s := by
  let S : Set ((ι → ℝ) × ℝ) :=
    (Set.univ.pi (fun i => Set.Iio (d i + s))) ×ˢ Set.Iio s
  let T : Set ((ι → ℝ) × ℝ) :=
    (fun x => (C *ᵥ x, d ⬝ᵥ x)) '' Set.Ici 0
  have hS : Convex ℝ S :=
    (convex_pi (fun _ _ => convex_Iio _)).prod (convex_Iio _)
  have hSo : IsOpen S :=
    (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Iio)).prod isOpen_Iio
  have hT : Convex ℝ T := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb _
    refine ⟨a • x + b • y, Set.mem_Ici.mpr ?_, ?_⟩
    · exact add_nonneg (smul_nonneg ha (Set.mem_Ici.mp hx)) (smul_nonneg hb (Set.mem_Ici.mp hy))
    simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul]
    rfl
  by_contra hno
  have hdis : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro _ h ⟨x, hx, rfl⟩
    apply hno
    exact ⟨x, fun i => sub_le_iff_le_add.mpr (le_of_lt (h.1 i (Set.mem_univ i))),
      sub_nonpos.mpr (le_of_lt h.2), hx, hs.le⟩
  obtain ⟨f, u, hleft, hright⟩ := geometric_hahn_banach_open hS hSo hT hdis
  have hd : (d, (0 : ℝ)) ∈ S := ⟨fun i _ => lt_add_of_pos_right _ hs, hs⟩
  -- The open box is unbounded in each negative coordinate direction.
  have hf (v : (ι → ℝ) × ℝ) (hv : 0 ≤ v) : 0 ≤ f v := by
    by_contra! hneg
    let a := (f (d, 0) - u) / f v
    have ha : 0 ≤ a := div_nonneg_of_nonpos (sub_nonpos.mpr (hleft _ hd).le) hneg.le
    have hle : (d, (0 : ℝ)) - a • v ≤ (d, 0) := sub_le_self _ (smul_nonneg ha hv)
    have h := hleft ((d, 0) - a • v)
      ⟨fun i hi => lt_of_le_of_lt (hle.1 i) (hd.1 i hi), lt_of_le_of_lt hle.2 hs⟩
    rw [map_sub, map_smul, smul_eq_mul, show a * f v = f (d, 0) - u from
      div_mul_cancel₀ _ hneg.ne, sub_sub_cancel] at h
    exact (lt_irrefl _ h)
  obtain ⟨p, t, hp, ht, hrep⟩ := positive_coordinates f hf
  have lower (x : ι → ℝ) (hx : 0 ≤ x) : u ≤ (C *ᵥ x) ⬝ᵥ p + (d ⬝ᵥ x) * t := by
    rw [← hrep]
    exact hright _ ⟨x, hx, rfl⟩
  rcases ht.eq_or_lt with rfl | ht'
  · have h := hleft (C *ᵥ z, 0) ⟨fun i _ => hstrict i, hs⟩
    rw [hrep, zero_mul, add_zero] at h
    exact h.not_ge (by simpa using lower z hz)
  · -- Skew-symmetry makes the functional agree at (d,0) and the image of p/t.
    have hnull : (C *ᵥ p) ⬝ᵥ p = 0 := by
      have h := dotProduct_transpose_mulVec C p p
      rw [hC, neg_mulVec, dotProduct_neg] at h
      rw [dotProduct_comm]
      linarith only [h]
    have h := lower (t⁻¹ • p) (smul_nonneg (inv_nonneg.mpr ht'.le) hp)
    rw [mulVec_smul, smul_dotProduct, hnull, smul_zero, zero_add, dotProduct_smul,
      smul_eq_mul, mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ ht'.ne', mul_one] at h
    have hd' := hleft _ hd
    rw [hrep, zero_mul, add_zero] at hd'
    exact hd'.not_ge h

theorem solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (zs : Fin m ⊕ Fin n → ℝ) (ws : ℝ) (hmin : IsMin58 (C57 A) (d57 b c) zs ws) (hpos : 0 < ws) :
    IsLeast {w : ℝ | Feasible53 A b c w} ws := by
  clear hm hn
  constructor
  · refine ⟨zs ∘ Sum.inr, zs ∘ Sum.inl, ?_, fun j => hmin.1.2.2.1 (.inr j),
      ?_, fun i => hmin.1.2.2.1 (.inl i)⟩
    · intro i
      simpa [C57, d57, fromBlocks_mulVec] using
        sub_le_iff_le_add.mp (hmin.1.1 (.inl i))
    · intro j
      simpa [C57, d57, fromBlocks_mulVec, neg_mulVec] using
        sub_le_iff_le_add.mp (hmin.1.1 (.inr j))
  · rintro w ⟨x, y, hx, hx0, hy, hy0⟩
    by_contra! hw
    obtain ⟨s, hs, hsw⟩ := exists_between (max_lt hw hpos)
    obtain ⟨hws, hs0⟩ := max_lt_iff.mp hs
    have hC : (C57 A)ᵀ = -C57 A := by
      simp [C57, fromBlocks_transpose, fromBlocks_neg]
    have hz : 0 ≤ Sum.elim y x := by
      rintro (i | j)
      · exact hy0 i
      · exact hx0 j
    have hstrict : ∀ i, (C57 A *ᵥ Sum.elim y x) i < d57 b c i + s := by
      rintro (i | j)
      · simpa [C57, d57, fromBlocks_mulVec, Function.comp_def] using
          lt_of_le_of_lt (hx i) (add_lt_add_right hws (b i))
      · simpa [C57, d57, fromBlocks_mulVec, neg_mulVec, Function.comp_def] using
          lt_of_le_of_lt (hy j) (add_lt_add_right hws ((-c) j))
    obtain ⟨z, h⟩ := complete_relaxation (C57 A) hC (d57 b c) _ hz s hs0 hstrict
    exact hsw.not_ge (hmin.2 z s h)
