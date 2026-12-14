-- Prove2me | solution 1 for TransvCZAlmostGood.proposition_3_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:50:01.548247+00:00
-- url     : https://prove2.me/submissions/b485ce4f-258f-474f-8204-2b60f7938c3e

import Mathlib
import Definitions.hex_0d.hex_86.Def_TransvCZAlmostGood_Simplicial

open TransvCZAlmostGood

namespace P2M_a45c9268

open Classical TensorProduct

section Comb

variable {V : Type} [PartialOrder V]

lemma vrank_lt_of_lt {s : Finset V} {u v : V} (hu : u ∈ s) (huv : u < v) :
    vrank s u < vrank s v := by
  unfold vrank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨u, by simp [hu, huv], by simp⟩
  · intro w hw
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.trans huv⟩

lemma vrank_lt_card {s : Finset V} {v : V} (hv : v ∈ s) : vrank s v < s.card := by
  unfold vrank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨v, hv, by simp⟩

lemma lt_of_chain {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {u v : V} (hu : u ∈ s)
    (hv : v ∈ s) (hne : u ≠ v) (h : ¬ v < u) : u < v := by
  rcases hs hu hv hne with h' | h'
  · exact lt_of_le_of_ne h' hne
  · exact absurd (lt_of_le_of_ne h' (Ne.symm hne)) h

lemma vrank_injOn {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) :
    Set.InjOn (vrank s) (s : Set V) := by
  intro u hu v hv huv
  by_contra hne
  rcases hs hu hv hne with h | h
  · have := vrank_lt_of_lt hu (lt_of_le_of_ne h hne); omega
  · have := vrank_lt_of_lt hv (lt_of_le_of_ne h (Ne.symm hne)); omega

lemma image_vrank {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) :
    s.image (vrank s) = Finset.range s.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    simp only [Finset.mem_image] at hk
    obtain ⟨v, hv, rfl⟩ := hk
    exact Finset.mem_range.2 (vrank_lt_card hv)
  · rw [Finset.card_range, Finset.card_image_of_injOn (vrank_injOn hs)]

lemma exists_vrank {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {k : ℕ}
    (hk : k < s.card) : ∃ v ∈ s, vrank s v = k := by
  have : k ∈ s.image (vrank s) := by rw [image_vrank hs]; exact Finset.mem_range.2 hk
  simpa using this

lemma vrank_erase {s : Finset V} {v u : V} :
    vrank (s.erase v) u = vrank s u - (if v ∈ s ∧ v < u then 1 else 0) := by
  unfold vrank
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (by simp [h.1, h.2])]
  · rw [Finset.erase_eq_of_notMem (by simpa using h)]
    simp

lemma front_erase_low {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {v : V} (hv : v ∈ s)
    {p : ℕ} (hvp : vrank s v ≤ p) :
    frontFace (s.erase v) p = (frontFace s (p + 1)).erase v := by
  ext u
  simp only [frontFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hne, hu⟩, hr⟩
    refine ⟨hne, hu, ?_⟩
    rw [vrank_erase] at hr
    split_ifs at hr <;> omega
  · rintro ⟨hne, hu, hr⟩
    refine ⟨⟨hne, hu⟩, ?_⟩
    rw [vrank_erase]
    split_ifs with h
    · omega
    · have h' : u < v := lt_of_chain hs hu hv hne (fun h'' => h ⟨hv, h''⟩)
      have := vrank_lt_of_lt hu h'
      omega

lemma back_erase_low {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {v : V} (hv : v ∈ s)
    {p : ℕ} (hvp : vrank s v ≤ p) :
    backFace (s.erase v) p = backFace s (p + 1) := by
  ext u
  simp only [backFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hne, hu⟩, hr⟩
    refine ⟨hu, ?_⟩
    rw [vrank_erase] at hr
    split_ifs at hr with h
    · have := vrank_lt_of_lt hv h.2; omega
    · have h' : u < v := lt_of_chain hs hu hv hne (fun h'' => h ⟨hv, h''⟩)
      have := vrank_lt_of_lt hu h'
      omega
  · rintro ⟨hu, hr⟩
    have hne : u ≠ v := by rintro rfl; omega
    refine ⟨⟨hne, hu⟩, ?_⟩
    rw [vrank_erase]
    split_ifs with h
    · omega
    · have h' : u < v := lt_of_chain hs hu hv hne (fun h'' => h ⟨hv, h''⟩)
      have := vrank_lt_of_lt hu h'
      omega

lemma front_erase_high {s : Finset V} {v : V} (hv : v ∈ s)
    {p : ℕ} (hvp : p < vrank s v) :
    frontFace (s.erase v) p = frontFace s p := by
  ext u
  simp only [frontFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hne, hu⟩, hr⟩
    refine ⟨hu, ?_⟩
    rw [vrank_erase] at hr
    split_ifs at hr with h
    · have := vrank_lt_of_lt hv h.2; omega
    · omega
  · rintro ⟨hu, hr⟩
    have hne : u ≠ v := by rintro rfl; omega
    refine ⟨⟨hne, hu⟩, ?_⟩
    rw [vrank_erase]
    split_ifs <;> omega

lemma back_erase_high {s : Finset V} {v : V} (hv : v ∈ s)
    {p : ℕ} (hvp : p < vrank s v) :
    backFace (s.erase v) p = (backFace s p).erase v := by
  ext u
  simp only [backFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hne, hu⟩, hr⟩
    refine ⟨hne, hu, ?_⟩
    rw [vrank_erase] at hr
    split_ifs at hr <;> omega
  · rintro ⟨hne, hu, hr⟩
    refine ⟨⟨hne, hu⟩, ?_⟩
    rw [vrank_erase]
    split_ifs with h
    · have := vrank_lt_of_lt hv h.2; omega
    · omega

lemma front_succ_erase {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {w : V} (hw : w ∈ s)
    {p : ℕ} (hwp : vrank s w = p + 1) :
    (frontFace s (p + 1)).erase w = frontFace s p := by
  ext u
  simp only [frontFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hne, hu, hr⟩
    refine ⟨hu, ?_⟩
    by_contra h
    have : vrank s u = vrank s w := by omega
    exact hne (vrank_injOn hs hu hw this)
  · rintro ⟨hu, hr⟩
    exact ⟨by rintro rfl; omega, hu, by omega⟩

lemma back_erase_eq {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {w : V} (hw : w ∈ s)
    {p : ℕ} (hwp : vrank s w = p) :
    (backFace s p).erase w = backFace s (p + 1) := by
  ext u
  simp only [backFace, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hne, hu, hr⟩
    refine ⟨hu, ?_⟩
    by_contra h
    have : vrank s u = vrank s w := by omega
    exact hne (vrank_injOn hs hu hw this)
  · rintro ⟨hu, hr⟩
    exact ⟨by rintro rfl; omega, hu, by omega⟩

/-- The combinatorial heart of the Leibniz rule. -/
lemma core {M : Type} [AddCommGroup M] (h2 : ∀ x : M, x + x = 0)
    (T : Finset V → Finset V → M) {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) {p : ℕ}
    (hcard : p + 2 ≤ s.card) :
    ∑ v ∈ s, T (frontFace (s.erase v) p) (backFace (s.erase v) p) =
      ∑ w ∈ frontFace s (p + 1), T ((frontFace s (p + 1)).erase w) (backFace s (p + 1)) +
      ∑ w ∈ backFace s p, T (frontFace s p) ((backFace s p).erase w) := by
  obtain ⟨a, ha, hra⟩ := exists_vrank hs (show p < s.card by omega)
  obtain ⟨b, hb, hrb⟩ := exists_vrank hs (show p + 1 < s.card by omega)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun v => vrank s v ≤ p)]
  rw [← Finset.sum_filter_add_sum_filter_not (frontFace s (p + 1)) (fun v => vrank s v ≤ p)]
  rw [← Finset.sum_filter_add_sum_filter_not (backFace s p) (fun v => vrank s v ≤ p)]
  have e1 : (frontFace s (p + 1)).filter (fun v => vrank s v ≤ p) =
      s.filter (fun v => vrank s v ≤ p) := by
    ext u; simp only [frontFace, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hu, _⟩, h⟩; exact ⟨hu, h⟩
    · rintro ⟨hu, h⟩; exact ⟨⟨hu, by omega⟩, h⟩
  have e2 : (frontFace s (p + 1)).filter (fun v => ¬ vrank s v ≤ p) = {b} := by
    ext u; simp only [frontFace, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hu, h1⟩, h2⟩
      exact vrank_injOn hs hu hb (by omega)
    · rintro rfl; exact ⟨⟨hb, by omega⟩, by omega⟩
  have e3 : (backFace s p).filter (fun v => vrank s v ≤ p) = {a} := by
    ext u; simp only [backFace, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hu, h1⟩, h2⟩
      exact vrank_injOn hs hu ha (by omega)
    · rintro rfl; exact ⟨⟨ha, by omega⟩, by omega⟩
  have e4 : (backFace s p).filter (fun v => ¬ vrank s v ≤ p) =
      s.filter (fun v => ¬ vrank s v ≤ p) := by
    ext u; simp only [backFace, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hu, _⟩, h⟩; exact ⟨hu, h⟩
    · rintro ⟨hu, h⟩; exact ⟨⟨hu, by omega⟩, h⟩
  rw [e1, e2, e3, e4, Finset.sum_singleton, Finset.sum_singleton,
    front_succ_erase hs hb hrb, back_erase_eq hs ha hra]
  have hX : ∑ v ∈ s.filter (fun v => vrank s v ≤ p),
      T (frontFace (s.erase v) p) (backFace (s.erase v) p) =
      ∑ v ∈ s.filter (fun v => vrank s v ≤ p),
      T ((frontFace s (p + 1)).erase v) (backFace s (p + 1)) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [front_erase_low hs hv.1 hv.2, back_erase_low hs hv.1 hv.2]
  have hY : ∑ v ∈ s.filter (fun v => ¬ vrank s v ≤ p),
      T (frontFace (s.erase v) p) (backFace (s.erase v) p) =
      ∑ v ∈ s.filter (fun v => ¬ vrank s v ≤ p),
      T (frontFace s p) ((backFace s p).erase v) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [front_erase_high hv.1 (by omega), back_erase_high hv.1 (by omega)]
  rw [hX, hY]
  set X := ∑ v ∈ s.filter (fun v => vrank s v ≤ p),
      T ((frontFace s (p + 1)).erase v) (backFace s (p + 1))
  set Y := ∑ v ∈ s.filter (fun v => ¬ vrank s v ≤ p),
      T (frontFace s p) ((backFace s p).erase v)
  set Z := T (frontFace s p) (backFace s (p + 1))
  have := h2 Z
  calc X + Y = X + Y + (Z + Z) := by rw [this, add_zero]
    _ = X + Z + (Z + Y) := by abel

end Comb

section Sheaf

variable {V : Type} [PartialOrder V] [Fintype V] {K : Type} [Field K]

lemma pmap_map {P : Type} [Preorder P] (F : PSheaf K P) {a b c : P} (h₁ : a ≤ b) (h₂ : b ≤ c)
    (x : F.obj a) : F.map h₂ (F.map h₁ x) = F.map (h₁.trans h₂) x :=
  (LinearMap.congr_fun (F.map_comp h₁ h₂) x).symm

variable {L : OSC V}

/-- Restriction of a cochain value at the face `s` up to the simplex `τ` (zero if `s` is not a
face of `τ`). -/
noncomputable def E (F : PSheaf K L.Simp) (α : Cochain F) (τ : L.Simp) (s : Finset V) :
    F.obj τ :=
  if h : s ∈ L.faces ∧ s ⊆ τ.1 then
    F.map (show (⟨s, h.1⟩ : L.Simp) ≤ τ from h.2) (α ⟨s, h.1⟩) else 0

lemma E_empty (F : PSheaf K L.Simp) (α : Cochain F) (τ : L.Simp) : E F α τ ∅ = 0 := by
  unfold E
  rw [dif_neg]
  rintro ⟨h, _⟩
  exact Finset.not_nonempty_empty (L.nonempty _ h)

lemma E_of_not_face (F : PSheaf K L.Simp) (α : Cochain F) (τ : L.Simp) {s : Finset V}
    (hs : s ∉ L.faces) : E F α τ s = 0 := by
  unfold E; rw [dif_neg]; exact fun h => hs h.1

lemma map_eq_E (F : PSheaf K L.Simp) (α : Cochain F) {σ τ : L.Simp} (h : σ ≤ τ) :
    F.map h (α σ) = E F α τ σ.1 := by
  unfold E
  rw [dif_pos ⟨σ.2, h⟩]
  rfl

lemma map_eq_E' (F : PSheaf K L.Simp) (α : Cochain F) {s : Finset V} (hs : s ∈ L.faces)
    {τ : L.Simp} (h : (⟨s, hs⟩ : L.Simp) ≤ τ) :
    F.map h (α ⟨s, hs⟩) = E F α τ s := by
  unfold E
  rw [dif_pos ⟨hs, h⟩]

lemma map_E (F : PSheaf K L.Simp) (α : Cochain F) {σ τ : L.Simp} (h : σ ≤ τ) {s : Finset V}
    (hs : s ⊆ σ.1) : F.map h (E F α σ s) = E F α τ s := by
  by_cases hf : s ∈ L.faces
  · have h1 : (⟨s, hf⟩ : L.Simp) ≤ σ := hs
    have h2 : (⟨s, hf⟩ : L.Simp) ≤ τ := hs.trans h
    rw [← map_eq_E' F α hf h1, ← map_eq_E' F α hf h2]
    exact pmap_map F h1 h _
  · rw [E_of_not_face F α σ hf, E_of_not_face F α τ hf, map_zero]

lemma frontFace_subset (s : Finset V) (p : ℕ) : frontFace s p ⊆ s := Finset.filter_subset _ _

lemma backFace_subset (s : Finset V) (p : ℕ) : backFace s p ⊆ s := Finset.filter_subset _ _

lemma simpCup_eq (F G : PSheaf K L.Simp) {σ : L.Simp} (p q : ℕ)
    (α : Cochain F) (β : Cochain G) (hc : σ.1.card = p + q + 1) :
    simpCup L p q F G α β σ = E F α σ (frontFace σ.1 p) ⊗ₜ[K] E G β σ (backFace σ.1 p) := by
  by_cases h1 : frontFace σ.1 p ∈ L.faces
  · by_cases h2 : backFace σ.1 p ∈ L.faces
    · have e : simpCup L p q F G α β σ =
          F.map (show (⟨frontFace σ.1 p, h1⟩ : L.Simp) ≤ σ from Finset.filter_subset _ _)
                (α ⟨frontFace σ.1 p, h1⟩) ⊗ₜ[K]
              G.map (show (⟨backFace σ.1 p, h2⟩ : L.Simp) ≤ σ from Finset.filter_subset _ _)
                (β ⟨backFace σ.1 p, h2⟩) := by
        unfold simpCup
        rw [if_pos hc, dif_pos h1]
        exact dif_pos h2
      rw [e, map_eq_E' F α h1, map_eq_E' G β h2]
    · have e : simpCup L p q F G α β σ = 0 := by
        unfold simpCup
        rw [if_pos hc, dif_pos h1]
        exact dif_neg h2
      rw [e, E_of_not_face G β σ h2, TensorProduct.tmul_zero]; rfl
  · have e : simpCup L p q F G α β σ = 0 := by
      unfold simpCup
      rw [if_pos hc]
      exact dif_neg h1
    rw [e, E_of_not_face F α σ h1, TensorProduct.zero_tmul]; rfl

lemma simpCup_zero (F G : PSheaf K L.Simp) {σ : L.Simp} (p q : ℕ)
    (α : Cochain F) (β : Cochain G) (hc : σ.1.card ≠ p + q + 1) :
    simpCup L p q F G α β σ = 0 := by
  unfold simpCup
  exact if_neg hc

lemma tensor_map_cup (F G : PSheaf K L.Simp) {σ τ : L.Simp} (h : σ ≤ τ) (p q : ℕ)
    (α : Cochain F) (β : Cochain G) :
    (F.tensor G).map h (simpCup L p q F G α β σ) =
      if σ.1.card = p + q + 1 then E F α τ (frontFace σ.1 p) ⊗ₜ[K] E G β τ (backFace σ.1 p)
      else 0 := by
  by_cases hc : σ.1.card = p + q + 1
  · rw [simpCup_eq F G p q α β hc, if_pos hc]
    show TensorProduct.map (F.map h) (G.map h) _ = _
    rw [TensorProduct.map_tmul, map_E F α h (frontFace_subset _ _),
      map_E G β h (backFace_subset _ _)]
  · rw [simpCup_zero F G p q α β hc, if_neg hc, map_zero]; rfl

lemma card_pos (σ : L.Simp) : 0 < σ.1.card := Finset.card_pos.2 (L.nonempty _ σ.2)

lemma sum_joined {M : Type} [AddCommMonoid M] (τ : L.Simp)
    {inst : Fintype {σ : L.Simp // Joined σ τ}} (f : Finset V → M) (hf : f ∅ = 0) :
    ∑ σ : {σ : L.Simp // Joined σ τ}, f σ.1.1 = ∑ v ∈ τ.1, f (τ.1.erase v) := by
  have key : ∀ v ∈ τ.1, f (τ.1.erase v) ≠ 0 → (τ.1.erase v) ∈ L.faces := by
    intro v _ hne
    apply L.down τ.1 τ.2 _ (Finset.erase_subset _ _)
    rw [Finset.nonempty_iff_ne_empty]
    rintro h; rw [h] at hne; exact hne hf
  have key2 : ∀ v (hv : v ∈ τ.1) (hne : f (τ.1.erase v) ≠ 0),
      TransvCZAlmostGood.Joined (X := L.Simp) ⟨τ.1.erase v, key v hv hne⟩ τ := by
    intro v hv hne
    refine ⟨Finset.erase_ssubset hv, ?_⟩
    have h1 : 0 < (τ.1.erase v).card := Finset.card_pos.2 (L.nonempty _ (key v hv hne))
    show τ.1.card - 1 = (τ.1.erase v).card - 1 + 1
    rw [Finset.card_erase_of_mem hv] at h1 ⊢
    omega
  symm
  refine Finset.sum_bij_ne_zero (fun v hv hne => ⟨⟨τ.1.erase v, key v hv hne⟩, key2 v hv hne⟩)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ _ => rfl)
  · intro v₁ hv₁ _ v₂ _ _ h
    have := congrArg (fun x : {σ : L.Simp // Joined σ τ} => x.1.1) h
    exact (Finset.erase_inj _ hv₁).1 this
  · intro σ _ hne
    obtain ⟨hlt, hdim⟩ := σ.2
    have hss : σ.1.1 ⊂ τ.1 := hlt
    obtain ⟨v, hvτ, hvσ⟩ := Finset.exists_of_ssubset hss
    have hc1 := card_pos σ.1
    have hc : τ.1.card = σ.1.1.card + 1 := by
      have : τ.1.card - 1 = σ.1.1.card - 1 + 1 := hdim
      have := card_pos τ
      omega
    have heq : τ.1.erase v = σ.1.1 := by
      have hins : insert v σ.1.1 = τ.1 := by
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.insert_subset hvτ hss.subset
        · rw [Finset.card_insert_of_notMem hvσ, hc]
      rw [← hins, Finset.erase_insert hvσ]
    refine ⟨v, hvτ, by rw [heq]; exact hne, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    exact heq

lemma coboundary_apply (F : PSheaf K L.Simp) (α : Cochain F) (τ : L.Simp) :
    coboundary F α τ = ∑ σ : {σ : L.Simp // Joined σ τ}, F.map σ.2.1.le (α σ) := rfl

lemma map_coboundary (F : PSheaf K L.Simp) (α : Cochain F) {ρ τ : L.Simp} (hρ : ρ ≤ τ) :
    F.map hρ (coboundary F α ρ) = ∑ w ∈ ρ.1, E F α τ (ρ.1.erase w) := by
  rw [coboundary_apply, map_sum]
  simp_rw [pmap_map F, map_eq_E F α]
  exact sum_joined ρ (E F α τ) (E_empty F α τ)

lemma E_coboundary (F : PSheaf K L.Simp) (α : Cochain F) (τ : L.Simp) (s : Finset V)
    (hs : s ⊆ τ.1) :
    E F (coboundary F α) τ s = ∑ w ∈ s, E F α τ (s.erase w) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [E_empty]
  · have hface : s ∈ L.faces := L.down τ.1 τ.2 s hs hne
    rw [← map_eq_E' F (coboundary F α) hface hs]
    exact map_coboundary F α (ρ := ⟨s, hface⟩) hs

/-- Degree-free Leibniz rule for the simplicial cup product. -/
theorem cup_leibniz [CharP K 2] (L : OSC V) (F G : PSheaf K L.Simp) (p q : ℕ)
    (α : Cochain F) (β : Cochain G) :
    coboundary (F.tensor G) (simpCup L p q F G α β) =
      simpCup L (p + 1) q F G (coboundary F α) β +
        simpCup L p (q + 1) F G α (coboundary G β) := by
  funext τ
  have hcup : ∀ (p q : ℕ) (α : Cochain F) (β : Cochain G), simpCup L p q F G α β τ =
      if τ.1.card = p + q + 1 then E F α τ (frontFace τ.1 p) ⊗ₜ[K] E G β τ (backFace τ.1 p)
      else 0 := by
    intro p q α β
    have := tensor_map_cup F G (le_refl τ) p q α β
    rwa [PSheaf.map_id, LinearMap.id_apply] at this
  have hL : coboundary (F.tensor G) (simpCup L p q F G α β) τ =
      ∑ v ∈ τ.1, (if (τ.1.erase v).card = p + q + 1 then
        E F α τ (frontFace (τ.1.erase v) p) ⊗ₜ[K] E G β τ (backFace (τ.1.erase v) p)
        else 0) := by
    rw [coboundary_apply]
    simp_rw [tensor_map_cup F G _ p q α β]
    exact sum_joined τ (fun s => if s.card = p + q + 1 then
      E F α τ (frontFace s p) ⊗ₜ[K] E G β τ (backFace s p) else 0) (by simp)
  rw [Pi.add_apply, hL, hcup, hcup]
  by_cases hc : τ.1.card = p + q + 2
  · rw [if_pos (by omega), if_pos (by omega)]
    rw [E_coboundary F α τ _ (frontFace_subset _ _),
      E_coboundary G β τ _ (backFace_subset _ _)]
    rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
    have hcard : ∀ v ∈ τ.1, (τ.1.erase v).card = p + q + 1 := by
      intro v hv; rw [Finset.card_erase_of_mem hv]; omega
    rw [Finset.sum_congr rfl (fun v hv => if_pos (hcard v hv))]
    exact core (fun x => by rw [← two_smul K x, CharTwo.two_eq_zero, zero_smul])
      (fun a b => E F α τ a ⊗ₜ[K] E G β τ b) (L.chain _ τ.2) (by omega)
  · rw [if_neg (by omega), if_neg (by omega)]
    refine (Finset.sum_eq_zero ?_).trans (add_zero 0).symm
    intro v hv
    exact if_neg (by rw [Finset.card_erase_of_mem hv]; omega)


lemma simpCup_self (F G : PSheaf K L.Simp) (p q : ℕ) (α : Cochain F) (β : Cochain G)
    (σ : L.Simp) :
    simpCup L p q F G α β σ = if σ.1.card = p + q + 1 then
      E F α σ (frontFace σ.1 p) ⊗ₜ[K] E G β σ (backFace σ.1 p) else 0 := by
  have := tensor_map_cup F G (le_refl σ) p q α β
  rwa [PSheaf.map_id, LinearMap.id_apply] at this

lemma cap_eval (F G : PSheaf K L.Simp) (p q : ℕ) (α : Cochain F) (x : Chain (F.tensor G))
    (β : Cochain G) (τ : L.Simp) :
    simpCap L p q F G α x τ (β τ) = ∑ σ : L.Simp,
      if σ.1.card = p + q + 1 ∧ backFace σ.1 p = τ.1 then
        x σ (E F α σ (frontFace σ.1 p) ⊗ₜ[K] E G β σ τ.1) else 0 := by
  unfold simpCap
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hσ : σ.1.card = p + q + 1 ∧ backFace σ.1 p = τ.1
  · erw [dif_pos hσ]
    rw [if_pos hσ]
    by_cases h1 : frontFace σ.1 p ∈ L.faces
    · erw [dif_pos h1]
      erw [LinearMap.dualMap_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
        map_eq_E' F α h1, map_eq_E G β]
    · erw [dif_neg h1]
      rw [E_of_not_face F α σ h1, TensorProduct.zero_tmul]
      exact (LinearMap.zero_apply _).trans (map_zero _).symm
  · erw [dif_neg hσ]
    rw [if_neg hσ]; rfl

lemma pairing_cap (F G : PSheaf K L.Simp) (p q : ℕ) (α : Cochain F)
    (x : Chain (F.tensor G)) (β : Cochain G) :
    pairing G β (simpCap L p q F G α x) = pairing (F.tensor G) (simpCup L p q F G α β) x := by
  unfold pairing
  rw [Finset.sum_congr rfl (fun τ _ => cap_eval F G p q α x β τ)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [simpCup_self]
  by_cases hc : σ.1.card = p + q + 1
  · rw [if_pos hc]
    by_cases hb : backFace σ.1 p ∈ L.faces
    · rw [Finset.sum_eq_single ⟨backFace σ.1 p, hb⟩]
      · rw [if_pos ⟨hc, rfl⟩]
      · intro τ _ hτ
        rw [if_neg]
        rintro ⟨_, h⟩
        exact hτ (Subtype.ext h.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [E_of_not_face G β σ hb, TensorProduct.tmul_zero]
      refine (Finset.sum_eq_zero ?_).trans (map_zero (x σ)).symm
      intro τ _
      rw [if_neg]
      rintro ⟨_, h⟩
      exact hb (h ▸ τ.2)
  · rw [if_neg hc]
    refine (Finset.sum_eq_zero ?_).trans (map_zero (x σ)).symm
    intro τ _
    rw [if_neg]
    rintro ⟨h, _⟩
    exact hc h

lemma boundary_apply (F : PSheaf K L.Simp) (y : Chain F) (σ : L.Simp) :
    boundary F y σ = ∑ τ : {τ : L.Simp // Joined σ τ}, (F.map τ.2.1.le).dualMap (y τ) := rfl

lemma pairing_boundary (G : PSheaf K L.Simp) (β : Cochain G) (y : Chain G) :
    pairing G β (boundary G y) = pairing G (coboundary G β) y := by
  unfold pairing
  have hL : ∀ σ : L.Simp, boundary G y σ (β σ) =
      ∑ τ : L.Simp, if Joined σ τ then y τ (E G β τ σ.1) else 0 := by
    intro σ
    rw [boundary_apply, LinearMap.sum_apply]
    simp_rw [LinearMap.dualMap_apply, map_eq_E G β]
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) (fun τ => y τ (E G β τ σ.1))).symm
  have hR : ∀ τ : L.Simp, y τ (coboundary G β τ) =
      ∑ σ : L.Simp, if Joined σ τ then y τ (E G β τ σ.1) else 0 := by
    intro τ
    rw [coboundary_apply, map_sum]
    simp_rw [map_eq_E G β]
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) (fun σ : L.Simp => y τ (E G β τ σ.1))).symm
  simp_rw [hL, hR]
  exact Finset.sum_comm

lemma pairing_add_left (G : PSheaf K L.Simp) (β β' : Cochain G) (y : Chain G) :
    pairing G (β + β') y = pairing G β y + pairing G β' y := by
  unfold pairing
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  exact map_add (y σ) (β σ) (β' σ)

lemma pairing_add_right (G : PSheaf K L.Simp) (β : Cochain G) (y z : Chain G) :
    pairing G β (y + z) = pairing G β y + pairing G β z := by
  unfold pairing
  rw [← Finset.sum_add_distrib]
  rfl

lemma chain_ext (G : PSheaf K L.Simp) {y z : Chain G}
    (h : ∀ β, pairing G β y = pairing G β z) : y = z := by
  funext ρ
  apply LinearMap.ext
  intro g
  have hβ := h (Pi.single ρ g)
  unfold pairing at hβ
  rw [Finset.sum_eq_single ρ, Finset.sum_eq_single ρ, Pi.single_eq_same] at hβ
  · exact hβ
  all_goals first
    | (intro σ _ hσ; rw [Pi.single_eq_of_ne hσ, map_zero])
    | (intro h; exact absurd (Finset.mem_univ _) h)

lemma card_backFace {s : Finset V} (hs : IsChain (· ≤ ·) (s : Set V)) (p : ℕ) :
    (backFace s p).card = s.card - p := by
  have h1 : ((backFace s p).image (vrank s)).card = (backFace s p).card :=
    Finset.card_image_of_injOn ((vrank_injOn hs).mono (Finset.coe_subset.2 (backFace_subset s p)))
  have h2 : (backFace s p).image (vrank s) = (Finset.range s.card).filter (fun k => p ≤ k) := by
    rw [← image_vrank hs, Finset.filter_image]
    rfl
  have h3 : (Finset.range s.card).filter (fun k => p ≤ k) = Finset.Ico p s.card := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [← h1, h2, h3, Nat.card_Ico]

/-- Leibniz rule for the cap product, deduced from the cup product rule by duality. -/
theorem cap_leibniz [CharP K 2] (L : OSC V) (F G : PSheaf K L.Simp) (p q : ℕ)
    (α : Cochain F) (x : Chain (F.tensor G)) :
    boundary G (simpCap L p (q + 1) F G α x) =
      simpCap L (p + 1) q F G (coboundary F α) x +
        simpCap L p q F G α (boundary (F.tensor G) x) := by
  apply chain_ext G
  intro β
  rw [pairing_boundary, pairing_cap, pairing_add_right, pairing_cap, pairing_cap,
    pairing_boundary, cup_leibniz, pairing_add_left, ← add_assoc, CharTwo.add_self_eq_zero,
    zero_add]

theorem cap_deg (L : OSC V) (F G : PSheaf K L.Simp) (p q : ℕ)
    (α : Cochain F) (x : Chain (F.tensor G)) :
    IsChainDeg (q + 1) (simpCap L p (q + 1) F G α x) := by
  intro τ hτ
  unfold simpCap
  apply Finset.sum_eq_zero
  intro σ _
  have hn : ¬ (σ.1.card = p + (q + 1) + 1 ∧ backFace σ.1 p = τ.1) := by
    rintro ⟨hc, hb⟩
    apply hτ
    show τ.1.card - 1 = q + 1
    rw [← hb, card_backFace (L.chain _ σ.2), hc]
    omega
  erw [dif_neg hn]

end Sheaf

end P2M_a45c9268

open Classical in
theorem solution {V : Type} [PartialOrder V] [Fintype V] {K : Type} [Field K] [Fintype K]
    [CharP K 2] (L : OSC V) (F G : PSheaf K L.Simp) (p q : ℕ) (α : Cochain F)
    (x : Chain (F.tensor G)) (hα : IsDeg p α) (hx : IsChainDeg (p + q + 1) x) :
    IsChainDeg (q + 1) (simpCap L p (q + 1) F G α x) ∧
      boundary G (simpCap L p (q + 1) F G α x) =
        simpCap L (p + 1) q F G (coboundary F α) x +
          simpCap L p q F G α (boundary (F.tensor G) x) :=
  ⟨P2M_a45c9268.cap_deg L F G p q α x, P2M_a45c9268.cap_leibniz L F G p q α x⟩
