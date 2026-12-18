-- Prove2me | solution 1 for KDistinctLB.claim_6_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:09:23.684486+00:00
-- url     : https://prove2.me/submissions/a5d7aae3-5dde-476c-9e03-b6f4a3d0f8a1

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted

open Classical

open KDistinctLB

namespace KD65

variable {n : ℕ}

section Split

variable (μ : Setoid (Fin n)) (i : Fin n)

lemma blk_split_eq_iff (j k : Fin n) :
    blk (splitSetoid μ i) j = blk (splitSetoid μ i) k ↔ (blk μ j = blk μ k ∧ (j = i ↔ k = i)) := by
  simp only [blk, Quotient.eq]
  unfold splitSetoid
  rw [Setoid.inf_iff_and, Setoid.ker_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using h2

lemma blk_split_ne (j : Fin n) (hj : j ≠ i) : blk (splitSetoid μ i) j ≠ blk (splitSetoid μ i) i := by
  intro h
  rw [blk_split_eq_iff] at h
  exact hj (h.2.mpr rfl)

/-- The block map `Quotient (split μ i) → Quotient μ`. -/
def proj : Quotient (splitSetoid μ i) → Quotient μ :=
  Quotient.lift (fun j => blk μ j) (fun a b h => Quotient.sound (Setoid.inf_iff_and.mp h).1)

lemma proj_blk (j : Fin n) : proj μ i (blk (splitSetoid μ i) j) = blk μ j := rfl

lemma blockSet_split_self : blockSet (splitSetoid μ i) (blk (splitSetoid μ i) i) = {i} := by
  ext k
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [blk_split_eq_iff]
  constructor
  · rintro ⟨_, h⟩
    exact h.mpr rfl
  · rintro rfl
    exact ⟨rfl, Iff.rfl⟩

lemma blockSet_split_ne (j : Fin n) (hj : j ≠ i) :
    blockSet (splitSetoid μ i) (blk (splitSetoid μ i) j) = (blockSet μ (blk μ j)).erase i := by
  ext k
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  rw [blk_split_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hk => hj (h2.mp hk), h1⟩
  · rintro ⟨hk, h1⟩
    exact ⟨h1, ⟨fun h => absurd h hk, fun h => absurd h hj⟩⟩

end Split

section Orbit

lemma permHPart_mul (π τ : Equiv.Perm (Fin n)) (h : HPart n) :
    permHPart (π * τ) h = permHPart π (permHPart τ h) := by
  unfold permHPart permPart
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [Setoid.comap_rel, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  · simp only [Finset.map_map]
    rfl

lemma permHPart_splitOff (π : Equiv.Perm (Fin n)) (h : HPart n) (i : Fin n) :
    permHPart π (splitOff h i) = splitOff (permHPart π h) (π i) := by
  unfold permHPart permPart splitOff splitSetoid
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [Setoid.comap_rel, Setoid.inf_iff_and, Setoid.ker_def]
    have hx : (π.symm x = i) ↔ (x = π i) := Equiv.symm_apply_eq π
    have hy : (π.symm y = i) ↔ (y = π i) := Equiv.symm_apply_eq π
    simp only [decide_eq_decide, hx, hy]
  · simp only [Finset.map_erase]
    rfl

lemma mem_block_iff (h : HPart n) (hhl : IsHighlighted h) (i : Fin n) (hi : i ∈ h.2)
    (y : Fin n) : y ∈ h.2 ↔ h.1 y i := by
  obtain ⟨b, hb⟩ := hhl
  rw [hb] at hi ⊢
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rw [← hi, blk, blk, Quotient.eq]

lemma permHPart_swap_fix (h : HPart n) (hhl : IsHighlighted h) (a b : Fin n)
    (ha : a ∈ h.2) (hb : b ∈ h.2) : permHPart (Equiv.swap a b) h = h := by
  have hrel : ∀ x, h.1 (Equiv.swap a b x) x := by
    intro x
    by_cases hxa : x = a
    · subst hxa
      rw [Equiv.swap_apply_left]
      exact ((mem_block_iff h hhl x ha b).mp hb)
    by_cases hxb : x = b
    · subst hxb
      rw [Equiv.swap_apply_right]
      exact ((mem_block_iff h hhl x hb a).mp ha)
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  unfold permHPart permPart
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [Setoid.comap_rel, Equiv.symm_swap]
    constructor
    · intro hxy
      exact h.1.trans (h.1.symm (hrel x)) (h.1.trans hxy (hrel y))
    · intro hxy
      exact h.1.trans (hrel x) (h.1.trans hxy (h.1.symm (hrel y)))
  · ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxa : x = a
      · subst hxa
        rw [Equiv.swap_apply_left]
        exact hb
      by_cases hxb : x = b
      · subst hxb
        rw [Equiv.swap_apply_right]
        exact ha
      rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      exact hx
    · intro hy
      refine ⟨Equiv.swap a b y, ?_, Equiv.swap_apply_self _ _ _⟩
      by_cases hya : y = a
      · subst hya
        rw [Equiv.swap_apply_left]
        exact hb
      by_cases hyb : y = b
      · subst hyb
        rw [Equiv.swap_apply_right]
        exact ha
      rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
      exact hy

lemma permHPart_one (h : HPart n) : permHPart 1 h = h := by
  unfold permHPart permPart
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [Setoid.comap_rel]
    rfl
  · ext y
    simp only [Finset.mem_map_equiv]
    rfl

lemma mem_horbit {h μ : HPart n} : μ ∈ horbit h ↔ ∃ π : Equiv.Perm (Fin n), permHPart π h = μ := by
  simp [horbit]

lemma isHighlighted_perm (π : Equiv.Perm (Fin n)) (h : HPart n) (hhl : IsHighlighted h) :
    IsHighlighted (permHPart π h) := by
  obtain ⟨b, hb⟩ := hhl
  induction b using Quotient.inductionOn with
  | h j =>
    refine ⟨blk (permPart π h.1) (π j), ?_⟩
    unfold permHPart
    rw [hb]
    ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, blockSet, Finset.mem_filter,
      Finset.mem_univ, true_and, blk, Quotient.eq]
    unfold permPart
    rw [Setoid.comap_rel, Equiv.symm_apply_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Equiv.symm_apply_apply]
      exact hx
    · intro hy
      exact ⟨π.symm y, hy, Equiv.apply_symm_apply _ _⟩

lemma card_perm (π : Equiv.Perm (Fin n)) (h : HPart n) : (permHPart π h).2.card = h.2.card := by
  simp [permHPart]

/-- Splitting a member of the orbit of `μ₂` lands in the orbit of `μ₁`. -/
lemma splitOff_mem_horbit (μ₂ : HPart n) (i : Fin n) (hhl : IsHighlighted μ₂) (hi : i ∈ μ₂.2)
    (μ : HPart n) (hμ : μ ∈ horbit μ₂) (i' : Fin n) (hi' : i' ∈ μ.2) :
    splitOff μ i' ∈ horbit (splitOff μ₂ i) := by
  obtain ⟨π, rfl⟩ := mem_horbit.mp hμ
  simp only [permHPart, Finset.mem_map, Equiv.coe_toEmbedding] at hi'
  obtain ⟨j, hj, rfl⟩ := hi'
  rw [mem_horbit]
  refine ⟨π * Equiv.swap i j, ?_⟩
  rw [permHPart_mul, permHPart_splitOff (Equiv.swap i j), Equiv.swap_apply_left,
    permHPart_swap_fix μ₂ hhl i j hi hj, permHPart_splitOff]

/-- The split relation recovers the partition. -/
lemma rel_iff_split (h : HPart n) (hhl : IsHighlighted h) (i : Fin n) (hi : i ∈ h.2) (x y : Fin n) :
    h.1 x y ↔ (splitSetoid h.1 i x y ∨ (x = i ∧ y ∈ h.2) ∨ (y = i ∧ x ∈ h.2)) := by
  have hB := mem_block_iff h hhl i hi
  unfold splitSetoid
  rw [Setoid.inf_iff_and, Setoid.ker_def]
  constructor
  · intro hxy
    by_cases hx : x = i
    · by_cases hy : y = i
      · left
        exact ⟨hxy, by simp [hx, hy]⟩
      · right; left
        subst hx
        exact ⟨rfl, (hB y).mpr (h.1.symm hxy)⟩
    · by_cases hy : y = i
      · right; right
        subst hy
        exact ⟨rfl, (hB x).mpr hxy⟩
      · left
        exact ⟨hxy, by simp [hx, hy]⟩
  · rintro (⟨hxy, _⟩ | ⟨rfl, hy⟩ | ⟨rfl, hx⟩)
    · exact hxy
    · exact h.1.symm ((hB y).mp hy)
    · exact (hB x).mp hx

lemma splitOff_inj (μ μ' : HPart n) (hhl : IsHighlighted μ) (hhl' : IsHighlighted μ')
    (i : Fin n) (hi : i ∈ μ.2) (hi' : i ∈ μ'.2) (heq : splitOff μ i = splitOff μ' i) : μ = μ' := by
  simp only [splitOff, Prod.mk.injEq] at heq
  obtain ⟨h1, h2⟩ := heq
  have hB : μ.2 = μ'.2 := by
    rw [← Finset.insert_erase hi, ← Finset.insert_erase hi', h2]
  refine Prod.ext ?_ hB
  ext x y
  rw [rel_iff_split μ hhl i hi, rel_iff_split μ' hhl' i hi', h1, hB]

end Orbit

noncomputable def singletons (μ : Setoid (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun b => blockSet μ (blk μ b) = {b}

lemma mem_singletons (μ : Setoid (Fin n)) (b : Fin n) :
    b ∈ singletons μ ↔ blockSet μ (blk μ b) = {b} := by
  simp [singletons]

lemma singleton_rel (μ : Setoid (Fin n)) (b : Fin n) (hb : b ∈ singletons μ) (y : Fin n) :
    μ y b ↔ y = b := by
  rw [mem_singletons] at hb
  have : y ∈ blockSet μ (blk μ b) ↔ y ∈ ({b} : Finset (Fin n)) := by rw [hb]
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    blk, Quotient.eq] at this
  exact this

lemma card_singletons (μ : Setoid (Fin n)) : (singletons μ).card = numBlocksOfSize μ 1 := by
  unfold numBlocksOfSize
  refine Finset.card_bij (fun b _ => blk μ b) ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold blockSize
    rw [(mem_singletons μ b).mp hb, Finset.card_singleton]
  · intro b hb b' hb' h
    exact ((singleton_rel μ b hb b').mp (Quotient.eq.mp h.symm)).symm
  · intro B hB
    have hB2 : (blockSet μ B).card = 1 := (Finset.mem_filter.mp hB).2
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hB2
    have hbB : b ∈ blockSet μ B := by rw [hb]; exact Finset.mem_singleton_self b
    have hbB2 : blk μ b = B := (Finset.mem_filter.mp hbB).2
    refine ⟨b, ?_, hbB2⟩
    rw [mem_singletons, hbB2, hb]

lemma blockSet_perm (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) (j : Fin n) :
    blockSet (permPart π μ) (blk (permPart π μ) (π j)) = (blockSet μ (blk μ j)).map π.toEmbedding := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, blockSet, Finset.mem_filter,
    Finset.mem_univ, true_and, blk, Quotient.eq]
  unfold permPart
  rw [Setoid.comap_rel, Equiv.symm_apply_apply]
  constructor
  · intro hy
    exact ⟨π.symm y, hy, Equiv.apply_symm_apply _ _⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Equiv.symm_apply_apply]
    exact hx

lemma mem_singletons_perm (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) (b : Fin n)
    (hb : b ∈ singletons μ) : π b ∈ singletons (permPart π μ) := by
  rw [mem_singletons, blockSet_perm, (mem_singletons μ b).mp hb]
  simp

lemma singletons_perm (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) :
    singletons (permPart π μ) = (singletons μ).map π.toEmbedding := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hy
    refine ⟨π.symm y, ?_, Equiv.apply_symm_apply _ _⟩
    have h := blockSet_perm π μ (π.symm y)
    rw [Equiv.apply_symm_apply, (mem_singletons _ y).mp hy] at h
    rw [mem_singletons]
    have h2 : (blockSet μ (blk μ (π.symm y))).map π.toEmbedding = ({π.symm y} : Finset (Fin n)).map
        π.toEmbedding := by
      rw [← h]
      simp
    exact Finset.map_injective _ h2
  · rintro ⟨x, hx, rfl⟩
    exact mem_singletons_perm π μ x hx

lemma permPart_mul (π τ : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) :
    permPart (π * τ) μ = permPart π (permPart τ μ) := by
  unfold permPart
  ext x y
  simp only [Setoid.comap_rel, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

lemma permPart_swap_singletons (μ : Setoid (Fin n)) (b c : Fin n) (hb : b ∈ singletons μ)
    (hc : c ∈ singletons μ) : permPart (Equiv.swap b c) μ = μ := by
  unfold permPart
  ext x y
  simp only [Setoid.comap_rel, Equiv.symm_swap]
  have hbr := singleton_rel μ b hb
  have hcr := singleton_rel μ c hc
  -- relations with the two singletons
  have key : ∀ x y : Fin n, μ x y → μ (Equiv.swap b c x) (Equiv.swap b c y) := by
    intro x y hxy
    by_cases hxb : x = b
    · subst hxb
      have hy : y = x := (hbr y).mp (μ.symm hxy)
      subst hy
      exact μ.refl _
    by_cases hxc : x = c
    · subst hxc
      have hy : y = x := (hcr y).mp (μ.symm hxy)
      subst hy
      exact μ.refl _
    have hyb : y ≠ b := fun h => hxb ((hbr x).mp (h ▸ hxy))
    have hyc : y ≠ c := fun h => hxc ((hcr x).mp (h ▸ hxy))
    rw [Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hyb hyc]
    exact hxy
  constructor
  · intro h
    have := key _ _ h
    simpa only [Equiv.swap_apply_self] using this
  · exact key x y

lemma mem_orbit {μ ν : Setoid (Fin n)} : ν ∈ orbit μ ↔ ∃ π : Equiv.Perm (Fin n), permPart π μ = ν := by
  simp [orbit]


/-! ### The hierarchy `μ_ℓ` -/

lemma hier_facts (k : ℕ) (h : HPart n) (hhl : IsHighlighted h) (hk : h.2.card = k) :
    ∀ j, j ≤ k - 1 →
      IsHighlighted (splitMax^[j] h) ∧ (splitMax^[j] h).2.card = k - j ∧
      (splitMax^[j] h).2 ⊆ h.2 ∧
      ∀ x, x ∉ h.2 → blockSet (splitMax^[j] h).1 (blk (splitMax^[j] h).1 x) =
        blockSet h.1 (blk h.1 x) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨hhl, ?_, subset_refl _, fun x _ => rfl⟩
    simpa using hk
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    set H := splitMax^[j] h with hH
    have hne : H.2.Nonempty := Finset.card_pos.mp (by omega)
    set m := H.2.max' hne with hmdef
    have hm : m ∈ H.2 := Finset.max'_mem _ _
    have hsplit : splitMax^[j + 1] h = splitOff H m := by
      rw [Function.iterate_succ_apply', ← hH, splitMax, dif_pos hne]
    rw [hsplit]
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨j0, hj0, hne0⟩ := Finset.exists_mem_ne (by omega : 1 < H.2.card) m
      refine ⟨blk (splitSetoid H.1 m) j0, ?_⟩
      show H.2.erase m = blockSet (splitSetoid H.1 m) (blk (splitSetoid H.1 m) j0)
      rw [blockSet_split_ne H.1 m j0 hne0]
      congr 1
      obtain ⟨b, hb⟩ := h1
      rw [hb] at hj0 ⊢
      have : blk H.1 j0 = b := (Finset.mem_filter.mp hj0).2
      rw [this]
    · show (H.2.erase m).card = k - (j + 1)
      rw [Finset.card_erase_of_mem hm]
      omega
    · exact (Finset.erase_subset m H.2).trans h3
    · intro x hx
      have hxm : x ≠ m := fun hxm => hx (h3 (hxm ▸ hm))
      show blockSet (splitSetoid H.1 m) (blk (splitSetoid H.1 m) x) = _
      rw [blockSet_split_ne H.1 m x hxm, h4 x hx]
      apply Finset.erase_eq_of_notMem
      intro hmx
      apply hx
      obtain ⟨b, hb⟩ := hhl
      have hmh : m ∈ h.2 := h3 hm
      rw [hb] at hmh ⊢
      have e1 : blk h.1 m = b := (Finset.mem_filter.mp hmh).2
      have e2 : blk h.1 m = blk h.1 x := (Finset.mem_filter.mp hmx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e2 ▸ e1⟩

lemma hier_succ (k ℓ : ℕ) (h : HPart n) (hℓ : ℓ ≤ k - 1) (hℓ1 : 1 ≤ ℓ)
    (hne : (hier h k (ℓ + 1)).2.Nonempty) :
    hier h k ℓ = splitOff (hier h k (ℓ + 1)) ((hier h k (ℓ + 1)).2.max' hne) := by
  unfold hier
  have : k - ℓ = (k - (ℓ + 1)) + 1 := by omega
  rw [this, Function.iterate_succ_apply', splitMax]
  unfold hier at hne
  rw [dif_pos hne]

/-- The non-highlighted singletons of a highlighted partition. -/
noncomputable def nhs (μ : HPart n) : Finset (Fin n) := (singletons μ.1).filter (fun x => x ∉ μ.2)

lemma card_nhs_perm (π : Equiv.Perm (Fin n)) (μ : HPart n) :
    (nhs μ).card ≤ (nhs (permHPart π μ)).card := by
  refine Finset.card_le_card_of_injOn (fun x => π x) ?_ (fun x _ y _ hxy => π.injective hxy)
  intro x hx
  simp only [nhs, Finset.coe_filter, Set.mem_setOf_eq] at hx ⊢
  refine ⟨mem_singletons_perm π μ.1 x hx.1, ?_⟩
  simp only [permHPart, Finset.mem_map, Equiv.coe_toEmbedding, not_exists, not_and]
  intro y hy hyx
  rw [π.injective hyx] at hy
  exact hx.2 hy


lemma map_swap_fix (B : Finset (Fin n)) (x y : Fin n) (hx : x ∉ B) (hy : y ∉ B) :
    B.map (Equiv.swap x y).toEmbedding = B := by
  ext z
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hwx : w ≠ x := fun h => hx (h ▸ hw)
    have hwy : w ≠ y := fun h => hy (h ▸ hw)
    rw [Equiv.swap_apply_of_ne_of_ne hwx hwy]
    exact hw
  · intro hz
    have hzx : z ≠ x := fun h => hx (h ▸ hz)
    have hzy : z ≠ y := fun h => hy (h ▸ hz)
    exact ⟨z, hz, Equiv.swap_apply_of_ne_of_ne hzx hzy⟩

lemma singletons_sub_nhs (k : ℕ) (hk2 : 2 ≤ k) (h : HPart n) (hhl : IsHighlighted h)
    (hk : h.2.card = k) (j : ℕ) (hj : j ≤ k - 1) :
    singletons h.1 ⊆ nhs (splitMax^[j] h) := by
  obtain ⟨_, _, h3, h4⟩ := hier_facts k h hhl hk j hj
  intro x hx
  have hxh : x ∉ h.2 := by
    intro hxh
    obtain ⟨b, hb⟩ := hhl
    have hbx : blk h.1 x = b := by
      rw [hb] at hxh
      exact (Finset.mem_filter.mp hxh).2
    have : h.2 = {x} := by
      rw [hb, ← hbx]
      exact (mem_singletons h.1 x).mp hx
    rw [this, Finset.card_singleton] at hk
    omega
  simp only [nhs, Finset.mem_filter]
  refine ⟨?_, fun h' => hxh (h3 h')⟩
  rw [mem_singletons, h4 x hxh]
  exact (mem_singletons h.1 x).mp hx

/-- Part (i) of Claim 6.5, in counting form. -/
lemma part_i (k : ℕ) (hk2 : 2 ≤ k) (h : HPart n) (hhl : IsHighlighted h) (hk : h.2.card = k)
    (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k - 1) :
    (Mcoll h k ℓ).card * (singletons h.1).card ≤ (ℓ + 1) * (Mcoll h k (ℓ + 1)).card := by
  have hF1 := hier_facts k h hhl hk (k - (ℓ + 1)) (by omega)
  have hHl : IsHighlighted (hier h k (ℓ + 1)) := hF1.1
  have hHc : (hier h k (ℓ + 1)).2.card = ℓ + 1 := by
    rw [show hier h k (ℓ + 1) = splitMax^[k - (ℓ + 1)] h from rfl, hF1.2.1]
    omega
  have hne : (hier h k (ℓ + 1)).2.Nonempty := Finset.card_pos.mp (by omega)
  have hm : (hier h k (ℓ + 1)).2.max' hne ∈ (hier h k (ℓ + 1)).2 := Finset.max'_mem _ _
  have hsucc := hier_succ k ℓ h hℓ hℓ1 hne
  set H := hier h k (ℓ + 1) with hHdef
  set m := H.2.max' hne with hmdef
  -- the two sets of pairs
  set P := ((Mcoll h k (ℓ + 1)) ×ˢ (Finset.univ : Finset (Fin n))).filter
    (fun p => p.2 ∈ p.1.2) with hPdef
  set Q := ((Mcoll h k ℓ) ×ˢ (Finset.univ : Finset (Fin n))).filter
    (fun p => p.2 ∈ nhs p.1) with hQdef
  have hP : P.card = (ℓ + 1) * (Mcoll h k (ℓ + 1)).card := by
    rw [hPdef, Finset.card_filter, Finset.sum_product]
    have hin : ∀ μ ∈ Mcoll h k (ℓ + 1),
        (∑ i : Fin n, if (μ, i).2 ∈ (μ, i).1.2 then 1 else 0) = ℓ + 1 := by
      intro μ hμ
      rw [← Finset.card_filter]
      have : (Finset.univ.filter (fun i : Fin n => (μ, i).2 ∈ (μ, i).1.2)) = μ.2 := by
        ext i
        simp
      rw [this]
      obtain ⟨π, rfl⟩ := mem_horbit.mp hμ
      rw [card_perm, hHc]
    rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul, mul_comm]
  have hQ : (Mcoll h k ℓ).card * (singletons h.1).card ≤ Q.card := by
    rw [hQdef, Finset.card_filter, Finset.sum_product]
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun ν hν => ?_)
    rw [← Finset.card_filter]
    have : (Finset.univ.filter (fun i : Fin n => (ν, i).2 ∈ nhs (ν, i).1)) = nhs ν := by
      ext i
      simp
    rw [this]
    obtain ⟨π, rfl⟩ := mem_horbit.mp hν
    exact (Finset.card_le_card (singletons_sub_nhs k hk2 h hhl hk (k - ℓ) (by omega))).trans
      (card_nhs_perm π _)
  have hQP : Q.card ≤ P.card := by
    refine Finset.card_le_card_of_surjOn (fun p => (splitOff p.1 p.2, p.2)) ?_
    rintro ⟨ν, x⟩ hq
    rw [hQdef, Finset.coe_filter] at hq
    obtain ⟨hνx, hx⟩ := hq
    have hν : ν ∈ Mcoll h k ℓ := (Finset.mem_product.mp hνx).1
    obtain ⟨π, rfl⟩ := mem_horbit.mp hν
    -- `ν = π (split H m) = split (π H) (π m)`
    have hν' : permHPart π (hier h k ℓ) = splitOff (permHPart π H) (π m) := by
      rw [hsucc, permHPart_splitOff]
    have hm'nhs : π m ∈ nhs (permHPart π (hier h k ℓ)) := by
      rw [hν']
      simp only [nhs, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [mem_singletons]
        exact blockSet_split_self _ _
      · show π m ∉ (permHPart π H).2.erase (π m)
        exact Finset.notMem_erase _ _
    have hx' : x ∈ nhs (permHPart π (hier h k ℓ)) := hx
    have hfix : permHPart (Equiv.swap x (π m)) (permHPart π (hier h k ℓ)) =
        permHPart π (hier h k ℓ) := by
      simp only [nhs, Finset.mem_filter] at hm'nhs hx'
      refine Prod.ext ?_ ?_
      · exact permPart_swap_singletons _ x (π m) hx'.1 hm'nhs.1
      · exact map_swap_fix _ x (π m) hx'.2 hm'nhs.2
    refine ⟨(permHPart (Equiv.swap x (π m) * π) H, x), ?_, ?_⟩
    · rw [hPdef, Finset.coe_filter]
      refine ⟨Finset.mem_product.mpr ⟨mem_horbit.mpr ⟨_, rfl⟩, Finset.mem_univ _⟩, ?_⟩
      show x ∈ H.2.map (Equiv.swap x (π m) * π).toEmbedding
      rw [Finset.mem_map]
      exact ⟨m, hm, by simp⟩
    · show (splitOff (permHPart (Equiv.swap x (π m) * π) H) x, x) = (permHPart π (hier h k ℓ), x)
      have hσm : (Equiv.swap x (π m) * π) m = x := by simp
      have e1 : splitOff (permHPart (Equiv.swap x (π m) * π) H) x =
          splitOff (permHPart (Equiv.swap x (π m) * π) H) ((Equiv.swap x (π m) * π) m) := by
        rw [hσm]
      rw [e1, ← permHPart_splitOff, ← hsucc, permHPart_mul, hfix]
  rw [← hP]
  exact hQ.trans hQP


/-! ### Part (ii): highlighting different `ℓ`-blocks -/

lemma block_rel (ν : Setoid (Fin n)) (b : Quotient ν) (x y : Fin n) (hx : x ∈ blockSet ν b) :
    ν x y ↔ y ∈ blockSet ν b := by
  have hx' : blk ν x = b := (Finset.mem_filter.mp hx).2
  constructor
  · intro hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Quotient.sound (ν.symm hxy)).trans hx'⟩
  · intro hy
    have hy' : blk ν y = b := (Finset.mem_filter.mp hy).2
    exact Quotient.exact (hx'.trans hy'.symm)

lemma exists_block_swap (ν : Setoid (Fin n)) (b1 b2 : Quotient ν)
    (hc : (blockSet ν b1).card = (blockSet ν b2).card) :
    ∃ τ : Equiv.Perm (Fin n), permPart τ ν = ν ∧
      (blockSet ν b1).map τ.toEmbedding = blockSet ν b2 := by
  by_cases h12 : b1 = b2
  · subst h12
    refine ⟨1, congrArg Prod.fst (permHPart_one (ν, ∅)), ?_⟩
    ext a
    simp only [Finset.mem_map_equiv]
    rfl
  have hdisj : ∀ x, x ∈ blockSet ν b1 → x ∉ blockSet ν b2 := by
    intro x h1 h2
    exact h12 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  let e : {x // x ∈ blockSet ν b1} ≃ {x // x ∈ blockSet ν b2} := Finset.equivOfCardEq hc
  let f : Fin n → Fin n := fun x =>
    if hx : x ∈ blockSet ν b1 then (e ⟨x, hx⟩).1
    else if hx2 : x ∈ blockSet ν b2 then (e.symm ⟨x, hx2⟩).1 else x
  have hf1 : ∀ x (hx : x ∈ blockSet ν b1), f x = (e ⟨x, hx⟩).1 := fun x hx => dif_pos hx
  have hf2 : ∀ x (hx : x ∈ blockSet ν b2), f x = (e.symm ⟨x, hx⟩).1 := by
    intro x hx
    have hx1 : x ∉ blockSet ν b1 := fun h1 => hdisj x h1 hx
    simp only [f, dif_neg hx1, dif_pos hx]
  have hf3 : ∀ x, x ∉ blockSet ν b1 → x ∉ blockSet ν b2 → f x = x := by
    intro x h1 h2
    simp only [f, dif_neg h1, dif_neg h2]
  have hmem1 : ∀ x, x ∈ blockSet ν b1 → f x ∈ blockSet ν b2 := by
    intro x hx
    rw [hf1 x hx]
    exact (e ⟨x, hx⟩).2
  have hmem2 : ∀ x, x ∈ blockSet ν b2 → f x ∈ blockSet ν b1 := by
    intro x hx
    rw [hf2 x hx]
    exact (e.symm ⟨x, hx⟩).2
  have hinv : Function.Involutive f := by
    intro x
    by_cases h1 : x ∈ blockSet ν b1
    · rw [hf2 (f x) (hmem1 x h1)]
      simp only [hf1 x h1, Subtype.coe_eta, Equiv.symm_apply_apply]
    by_cases h2 : x ∈ blockSet ν b2
    · rw [hf1 (f x) (hmem2 x h2)]
      simp only [hf2 x h2, Subtype.coe_eta, Equiv.apply_symm_apply]
    rw [hf3 x h1 h2, hf3 x h1 h2]
  have hrel : ∀ x y, ν x y → ν (f x) (f y) := by
    intro x y hxy
    by_cases h1 : x ∈ blockSet ν b1
    · have hy : y ∈ blockSet ν b1 := (block_rel ν b1 x y h1).mp hxy
      exact (block_rel ν b2 (f x) (f y) (hmem1 x h1)).mpr (hmem1 y hy)
    by_cases h2 : x ∈ blockSet ν b2
    · have hy : y ∈ blockSet ν b2 := (block_rel ν b2 x y h2).mp hxy
      exact (block_rel ν b1 (f x) (f y) (hmem2 x h2)).mpr (hmem2 y hy)
    have hy1 : y ∉ blockSet ν b1 := fun hy => h1 ((block_rel ν b1 y x hy).mp (ν.symm hxy))
    have hy2 : y ∉ blockSet ν b2 := fun hy => h2 ((block_rel ν b2 y x hy).mp (ν.symm hxy))
    rw [hf3 x h1 h2, hf3 y hy1 hy2]
    exact hxy
  refine ⟨hinv.toPerm f, ?_, ?_⟩
  · unfold permPart
    ext x y
    rw [Setoid.comap_rel, Function.Involutive.toPerm_symm, Function.Involutive.coe_toPerm]
    constructor
    · intro h
      have := hrel _ _ h
      rwa [hinv x, hinv y] at this
    · exact hrel x y
  · ext z
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Function.Involutive.coe_toPerm]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hmem1 x hx
    · intro hz
      exact ⟨f z, hmem2 z hz, hinv z⟩

lemma numBlocks_perm (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) (ℓ : ℕ) :
    numBlocksOfSize μ ℓ ≤ numBlocksOfSize (permPart π μ) ℓ := by
  unfold numBlocksOfSize
  refine Finset.card_le_card_of_injOn (fun B => blk (permPart π μ) (π (Quotient.out B))) ?_ ?_
  · intro B hB
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hB ⊢
    unfold blockSize at hB ⊢
    rw [blockSet_perm, Finset.card_map, blk, Quotient.out_eq]
    exact hB
  · intro B _ B' _ hBB
    have h1 : permPart π μ (π (Quotient.out B)) (π (Quotient.out B')) := Quotient.exact hBB
    unfold permPart at h1
    rw [Setoid.comap_rel, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
    rw [← Quotient.out_eq B, ← Quotient.out_eq B']
    exact Quotient.sound h1

lemma numBlocks_hier (k : ℕ) (h : HPart n) (hhl : IsHighlighted h) (hk : h.2.card = k)
    (j : ℕ) (hj : j ≤ k - 1) (ℓ : ℕ) (hℓk : ℓ ≠ k) :
    numBlocksOfSize h.1 ℓ ≤ numBlocksOfSize (splitMax^[j] h).1 ℓ := by
  obtain ⟨_, _, _, h4⟩ := hier_facts k h hhl hk j hj
  have hout : ∀ B : Quotient h.1, blockSize h.1 B = ℓ → Quotient.out B ∉ h.2 := by
    intro B hB hx
    obtain ⟨b, hb⟩ := hhl
    have hxb : blk h.1 (Quotient.out B) = b := by
      rw [hb] at hx
      exact (Finset.mem_filter.mp hx).2
    rw [blk, Quotient.out_eq] at hxb
    apply hℓk
    rw [← hB, ← hk, hb, ← hxb]
    rfl
  unfold numBlocksOfSize
  refine Finset.card_le_card_of_injOn
    (fun B => blk (splitMax^[j] h).1 (Quotient.out B)) ?_ ?_
  · intro B hB
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hB ⊢
    unfold blockSize at hB ⊢
    rw [h4 _ (hout B hB), blk, Quotient.out_eq]
    exact hB
  · intro B hB B' hB' hBB
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hB hB'
    have hmem : Quotient.out B' ∈ blockSet (splitMax^[j] h).1
        (blk (splitMax^[j] h).1 (Quotient.out B)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBB.symm⟩
    rw [h4 _ (hout B hB)] at hmem
    have := (Finset.mem_filter.mp hmem).2
    rw [blk, blk, Quotient.out_eq, Quotient.out_eq] at this
    exact this.symm

/-- Part (ii) of Claim 6.5, in counting form. -/
lemma part_ii (k : ℕ) (hk2 : 2 ≤ k) (h : HPart n) (hhl : IsHighlighted h) (hk : h.2.card = k)
    (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k - 1) :
    (McollCirc h k ℓ).card * numBlocksOfSize h.1 ℓ ≤ (Mcoll h k ℓ).card := by
  have hF := hier_facts k h hhl hk (k - ℓ) (by omega)
  have hHl : IsHighlighted (hier h k ℓ) := hF.1
  have hHc : (hier h k ℓ).2.card = ℓ := by
    rw [show hier h k ℓ = splitMax^[k - ℓ] h from rfl, hF.2.1]
    omega
  have hnb : numBlocksOfSize h.1 ℓ ≤ numBlocksOfSize (hier h k ℓ).1 ℓ :=
    numBlocks_hier k h hhl hk (k - ℓ) (by omega) ℓ (by omega)
  set H := hier h k ℓ with hHdef
  have hmaps : ∀ μ ∈ Mcoll h k ℓ, μ.1 ∈ McollCirc h k ℓ := by
    intro μ hμ
    obtain ⟨π, rfl⟩ := mem_horbit.mp hμ
    exact mem_orbit.mpr ⟨π, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun ν hν => ?_)
  obtain ⟨π, rfl⟩ := mem_orbit.mp hν
  -- the `ℓ`-blocks of `ν` give distinct members of the fibre
  obtain ⟨bH, hbH⟩ := hHl
  have hne : H.2.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j0, hj0⟩ := hne
  have hj0b : blk H.1 j0 = bH := by
    rw [hbH] at hj0
    exact (Finset.mem_filter.mp hj0).2
  have hHmap : H.2.map π.toEmbedding = blockSet (permPart π H.1) (blk (permPart π H.1) (π j0)) := by
    rw [blockSet_perm, hj0b, ← hbH]
  calc numBlocksOfSize h.1 ℓ ≤ numBlocksOfSize H.1 ℓ := hnb
    _ ≤ numBlocksOfSize (permPart π H.1) ℓ := numBlocks_perm π H.1 ℓ
    _ ≤ ((Mcoll h k ℓ).filter (fun μ => μ.1 = permPart π H.1)).card := by
      unfold numBlocksOfSize
      refine Finset.card_le_card_of_injOn (fun b => (permPart π H.1, blockSet (permPart π H.1) b))
        ?_ ?_
      · intro b hb
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hb
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨?_, rfl⟩
        have hcard : (blockSet (permPart π H.1) (blk (permPart π H.1) (π j0))).card =
            (blockSet (permPart π H.1) b).card := by
          rw [← hHmap, Finset.card_map, hHc]
          exact hb.symm
        obtain ⟨τ, hτ1, hτ2⟩ := exists_block_swap _ _ b hcard
        show _ ∈ horbit H
        rw [mem_horbit]
        refine ⟨τ * π, ?_⟩
        rw [permHPart_mul]
        simp only [permHPart]
        rw [hHmap, hτ1, hτ2]
      · intro b _ b' _ hbb
        have hbb' : blockSet (permPart π H.1) b = blockSet (permPart π H.1) b' := congrArg Prod.snd hbb
        have hmem : Quotient.out b ∈ blockSet (permPart π H.1) b' := by
          rw [← hbb']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq b⟩
        have h2 : blk (permPart π H.1) (Quotient.out b) = b' := (Finset.mem_filter.mp hmem).2
        rw [← h2, blk, Quotient.out_eq]

end KD65

open KD65 in
/-- **Claim 6.5** (arXiv:2604.05133v2, p. 36). -/
theorem solution :
    ∀ (k : ℕ), 2 ≤ k → ∀ c₀ : ℝ, 0 < c₀ → ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (h : HPart n), IsKDistBase k c₀ h → ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 →
        c * n * (Mcoll h k ℓ).card ≤ (Mcoll h k (ℓ + 1)).card ∧
          c * n * (McollCirc h k ℓ).card ≤ (Mcoll h k ℓ).card := by
  intro k hk2 c₀ hc₀
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨c₀ / k, div_pos hc₀ hkpos, ?_⟩
  intro n h hbase ℓ hℓ1 hℓ
  obtain ⟨hhl, hk, _, hblocks⟩ := hbase
  have hs1 : c₀ * n ≤ numBlocksOfSize h.1 1 := hblocks 1 le_rfl (by omega)
  have hsℓ : c₀ * n ≤ numBlocksOfSize h.1 ℓ := hblocks ℓ hℓ1 hℓ
  have hi := part_i k hk2 h hhl hk ℓ hℓ1 hℓ
  have hii := part_ii k hk2 h hhl hk ℓ hℓ1 hℓ
  rw [card_singletons] at hi
  have hi' : ((Mcoll h k ℓ).card : ℝ) * numBlocksOfSize h.1 1 ≤
      ((ℓ : ℝ) + 1) * (Mcoll h k (ℓ + 1)).card := by exact_mod_cast hi
  have hii' : ((McollCirc h k ℓ).card : ℝ) * numBlocksOfSize h.1 ℓ ≤ (Mcoll h k ℓ).card := by
    exact_mod_cast hii
  have hℓk : (ℓ : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : ℓ + 1 ≤ k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hM0 : (0 : ℝ) ≤ (Mcoll h k ℓ).card := Nat.cast_nonneg _
  have hM1 : (0 : ℝ) ≤ (Mcoll h k (ℓ + 1)).card := Nat.cast_nonneg _
  have hMc : (0 : ℝ) ≤ (McollCirc h k ℓ).card := Nat.cast_nonneg _
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hkpos]
    calc c₀ * n * (Mcoll h k ℓ).card ≤ numBlocksOfSize h.1 1 * (Mcoll h k ℓ).card :=
          mul_le_mul_of_nonneg_right hs1 hM0
      _ = (Mcoll h k ℓ).card * numBlocksOfSize h.1 1 := mul_comm _ _
      _ ≤ ((ℓ : ℝ) + 1) * (Mcoll h k (ℓ + 1)).card := hi'
      _ ≤ k * (Mcoll h k (ℓ + 1)).card := mul_le_mul_of_nonneg_right hℓk hM1
      _ = (Mcoll h k (ℓ + 1)).card * k := mul_comm _ _
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hkpos]
    calc c₀ * n * (McollCirc h k ℓ).card ≤ numBlocksOfSize h.1 ℓ * (McollCirc h k ℓ).card :=
          mul_le_mul_of_nonneg_right hsℓ hMc
      _ = (McollCirc h k ℓ).card * numBlocksOfSize h.1 ℓ := mul_comm _ _
      _ ≤ (Mcoll h k ℓ).card := hii'
      _ = (Mcoll h k ℓ).card * 1 := (mul_one _).symm
      _ ≤ (Mcoll h k ℓ).card * k := mul_le_mul_of_nonneg_left hk1 hM0
