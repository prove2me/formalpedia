-- Prove2me | solution 1 for SymBreakQGT.lemma_J_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:54:25.338567+00:00
-- url     : https://prove2.me/submissions/e3c34bf8-f5d6-4c85-9e3c-86ea3256bf6a

import Mathlib
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN
import Definitions.hex_29.hex_d3.Def_SymBreakQGT_SchurBlock

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT
namespace HJ
open OneHalfDeFinetti

variable {D : ℕ}

lemma dpi_mulVec (lam : Fin D → ℕ) (X : Matrix (Fin D) (Fin D) ℂ) (u : SlotIdx lam → ℂ)
    (x : SlotIdx lam) :
    (dpi lam X *ᵥ u) x = ∑ c, ∑ b, X (x c) b * u (Function.update x c b) := by
  classical
  simp only [Matrix.mulVec, dotProduct, dpi, Matrix.of_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hinj : Function.Injective (fun b : Fin D => Function.update x c b) := by
    intro b b' h
    have := congrFun h c
    simpa using this
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun b => Function.update x c b)))]
  · rw [Finset.sum_image (fun b _ b' _ h => hinj h)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Function.update_self, Finset.prod_eq_one, mul_one]
    intro c' hc'
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hc'), if_pos rfl]
  · intro y _ hy
    have : ∃ c' ∈ Finset.univ.erase c, x c' ≠ y c' := by
      by_contra hcon
      apply hy
      rw [Finset.mem_image]
      refine ⟨y c, Finset.mem_univ _, ?_⟩
      funext c'
      by_cases h : c' = c
      · subst h; simp
      · rw [Function.update_of_ne h]
        by_contra h2
        exact hcon ⟨c', Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩, h2⟩
    obtain ⟨c', hc', hne⟩ := this
    rw [Finset.prod_eq_zero hc' (if_neg hne)]; ring

/-- Column antisymmetry. -/
def Anti (lam : Fin D → ℕ) (u : SlotIdx lam → ℂ) : Prop :=
  ∀ c c' : Cell lam, c ≠ c' → c.1.2 = c'.1.2 → ∀ x : SlotIdx lam, u (x ∘ Equiv.swap c c') = - u x

lemma anti_dpi (lam : Fin D → ℕ) (X : Matrix (Fin D) (Fin D) ℂ) (u : SlotIdx lam → ℂ)
    (h : Anti lam u) : Anti lam (dpi lam X *ᵥ u) := by
  classical
  intro c c' hne hcol x
  rw [dpi_mulVec, dpi_mulVec, ← Finset.sum_neg_distrib]
  rw [show (∑ e, -∑ b, X (x e) b * u (Function.update x e b)) =
      ∑ e, -∑ b, X (x (Equiv.swap c c' e)) b * u (Function.update x (Equiv.swap c c' e) b) from
      (Equiv.sum_comp (Equiv.swap c c')
        (fun e => -∑ b, X (x e) b * u (Function.update x e b))).symm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have : Function.update (x ∘ Equiv.swap c c') e b =
      Function.update x (Equiv.swap c c' e) b ∘ Equiv.swap c c' := by
    funext z
    simp only [Function.update_apply, Function.comp, EmbeddingLike.apply_eq_iff_eq]
  rw [this, h c c' hne hcol]
  simp [Function.comp]

/-- Column block content. -/
def G2 (μ : Fin D → ℝ) (lam : Fin D → ℕ) (x : SlotIdx lam) : Prop :=
  ∀ (j : ℕ) (m : ℝ),
    (Finset.univ.filter (fun c : Cell lam => c.1.2 = j ∧ μ (x c) = m)).card =
      (Finset.univ.filter (fun c : Cell lam => c.1.2 = j ∧ μ c.1.1 = m)).card

def PE (μ : Fin D → ℝ) (lam : Fin D → ℕ) (u : SlotIdx lam → ℂ) : Prop :=
  Anti lam u ∧ ∀ x, u x ≠ 0 → G2 μ lam x

lemma PE_dpi (μ : Fin D → ℝ) (lam : Fin D → ℕ) (L : Matrix (Fin D) (Fin D) ℂ) (hL : L ∈ lAlg μ)
    (u : SlotIdx lam → ℂ) (h : PE μ lam u) : PE μ lam (dpi lam L *ᵥ u) := by
  classical
  refine ⟨anti_dpi lam L u h.1, ?_⟩
  intro x hx
  rw [dpi_mulVec] at hx
  obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hL1 : L (x c) b ≠ 0 := left_ne_zero_of_mul hb
  have hu := right_ne_zero_of_mul hb
  have hμ : μ (x c) = μ b := by
    by_contra hh
    exact hL1 (hL _ _ hh)
  have key : ∀ c'', μ (Function.update x c b c'') = μ (x c'') := by
    intro c''
    by_cases h' : c'' = c
    · subst h'; simp [hμ]
    · rw [Function.update_of_ne h']
  have := h.2 _ hu
  intro j m
  have := this j m
  simp only [key] at this
  exact this

lemma PE_zero (μ : Fin D → ℝ) (lam : Fin D → ℕ) : PE μ lam 0 :=
  ⟨fun _ _ _ _ _ => by simp, fun x hx => absurd rfl hx⟩

lemma PE_add (μ : Fin D → ℝ) (lam : Fin D → ℕ) (u v : SlotIdx lam → ℂ) (hu : PE μ lam u)
    (hv : PE μ lam v) : PE μ lam (u + v) := by
  refine ⟨fun c c' hne hcol x => ?_, fun x hx => ?_⟩
  · simp only [Pi.add_apply, hu.1 c c' hne hcol, hv.1 c c' hne hcol]; ring
  · by_cases h : u x = 0
    · refine hv.2 x ?_
      intro h2; apply hx; simp [h, h2]
    · exact hu.2 x h

lemma PE_smul (μ : Fin D → ℝ) (lam : Fin D → ℕ) (a : ℂ) (u : SlotIdx lam → ℂ) (hu : PE μ lam u) :
    PE μ lam (a • u) := by
  refine ⟨fun c c' hne hcol x => ?_, fun x hx => ?_⟩
  · simp only [Pi.smul_apply, hu.1 c c' hne hcol, smul_eq_mul]; ring
  · refine hu.2 x ?_
    intro h; apply hx; simp [h]


lemma cell_lt (lam : Fin D → ℕ) (c : Cell lam) : c.1.2 < ∑ i, lam i := by
  have := c.2
  simp only [cells, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at this
  exact this.1.2

lemma cell_lt' (lam : Fin D → ℕ) (c : Cell lam) : c.1.2 < lam c.1.1 := by
  have := c.2
  simp only [cells, Finset.mem_filter] at this
  exact this.2

lemma mem_cells (lam : Fin D → ℕ) (a : Fin D) (j : ℕ) (h : j < lam a) : (a, j) ∈ cells lam := by
  simp only [cells, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
    true_and]
  exact ⟨lt_of_lt_of_le h (Finset.single_le_sum (f := lam) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a)), h⟩

lemma anti_hwVec (lam : Fin D → ℕ) : Anti lam (hwVec lam) := by
  classical
  intro c c' hne hcol x
  obtain ⟨⟨a1, j1⟩, h1⟩ := c
  obtain ⟨⟨a2, j2⟩, h2⟩ := c'
  simp only at hcol
  subst hcol
  have ha : a1 ≠ a2 := by intro h; apply hne; subst h; rfl
  have hj : j1 ∈ Finset.range (∑ i, lam i) :=
    Finset.mem_range.mpr (cell_lt lam ⟨(a1, j1), h1⟩)
  unfold hwVec
  rw [← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ _ hj]
  have e1 : colMat lam (x ∘ Equiv.swap (⟨(a1, j1), h1⟩ : Cell lam) ⟨(a2, j1), h2⟩) j1 =
      (colMat lam x j1).submatrix (Equiv.swap a1 a2) id := by
    ext a b
    simp only [colMat, Matrix.of_apply, Matrix.submatrix_apply, id]
    by_cases e : a = a1
    · subst e
      rw [Equiv.swap_apply_left]
      simp [h1, h2]
    · by_cases e' : a = a2
      · subst e'
        rw [Equiv.swap_apply_right]
        simp [h1, h2]
      · rw [Equiv.swap_apply_of_ne_of_ne e e']
        by_cases hc : (a, j1) ∈ cells lam
        · simp only [dif_pos hc, Function.comp]
          have hs : Equiv.swap (⟨(a1, j1), h1⟩ : Cell lam) ⟨(a2, j1), h2⟩ ⟨(a, j1), hc⟩ =
              ⟨(a, j1), hc⟩ := by
            apply Equiv.swap_apply_of_ne_of_ne
            · intro h; apply e; simpa using congrArg (fun c : Cell lam => c.1.1) h
            · intro h; apply e'; simpa using congrArg (fun c : Cell lam => c.1.1) h
          simp only [hs]
        · simp [dif_neg hc]
  have e2 : ∀ j ∈ (Finset.range (∑ i, lam i)).erase j1,
      colMat lam (x ∘ Equiv.swap (⟨(a1, j1), h1⟩ : Cell lam) ⟨(a2, j1), h2⟩) j = colMat lam x j := by
    intro j hj'
    have hjne := Finset.ne_of_mem_erase hj'
    ext a b
    simp only [colMat, Matrix.of_apply]
    by_cases hc : (a, j) ∈ cells lam
    · simp only [dif_pos hc, Function.comp]
      have hs : Equiv.swap (⟨(a1, j1), h1⟩ : Cell lam) ⟨(a2, j1), h2⟩ ⟨(a, j), hc⟩ =
          ⟨(a, j), hc⟩ := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h; apply hjne; simpa using congrArg (fun c : Cell lam => c.1.2) h
        · intro h; apply hjne; simpa using congrArg (fun c : Cell lam => c.1.2) h
      simp only [hs]
    · simp [dif_neg hc]
  rw [e1, Finset.prod_congr rfl (fun j hj' => by rw [e2 j hj']), Matrix.det_permute]
  simp [Equiv.Perm.sign_swap ha]

lemma G2_hwVec (μ : Fin D → ℝ) (lam : Fin D → ℕ) (x : SlotIdx lam) (hx : hwVec lam x ≠ 0) :
    G2 μ lam x := by
  classical
  intro j m
  by_cases hjn : j < ∑ i, lam i
  swap
  · have : ∀ c : Cell lam, c.1.2 ≠ j := fun c h => hjn (h ▸ cell_lt lam c)
    simp [this]
  have hdet : (colMat lam x j).det ≠ 0 := by
    unfold hwVec at hx
    exact (Finset.prod_ne_zero_iff.mp hx) j (Finset.mem_range.mpr hjn)
  let f : Fin D → Fin D := fun a => if h : (a, j) ∈ cells lam then x ⟨(a, j), h⟩ else a
  have hcm : colMat lam x j = Matrix.of fun a b => if f a = b then (1:ℂ) else 0 := by
    ext a b
    simp only [colMat, Matrix.of_apply, f]
    by_cases hc : (a, j) ∈ cells lam
    · simp [dif_pos hc]
    · simp [dif_neg hc]
  have finj : Function.Injective f := by
    intro a a' h
    by_contra hne
    apply hdet
    rw [hcm]
    exact Matrix.det_zero_of_row_eq hne (by funext b; simp [h])
  have fS : ∀ a, (a, j) ∈ cells lam → (f a, j) ∈ cells lam := by
    intro a ha
    by_contra hn
    have h1 : f (f a) = f a := by
      show (if h : (f a, j) ∈ cells lam then x ⟨(f a, j), h⟩ else f a) = f a
      rw [dif_neg hn]
    have := finj h1
    rw [this] at hn; exact hn ha
  have hcj : ∀ c : Cell lam, c.1.2 = j → (c.1.1, j) ∈ cells lam := by
    intro c hc
    obtain ⟨⟨a, j'⟩, h⟩ := c
    simp only at hc; subst hc; exact h
  have fx : ∀ c : Cell lam, c.1.2 = j → x c = f c.1.1 := by
    intro c hc
    obtain ⟨⟨a, j'⟩, h⟩ := c
    simp only at hc; subst hc
    simp [f, h]
  refine Finset.card_bij (fun c hc => (⟨(x c, j), by
    rw [fx c (Finset.mem_filter.mp hc).2.1]
    exact fS _ (hcj c (Finset.mem_filter.mp hc).2.1)⟩ : Cell lam)) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hc.2
  · intro c hc c' hc' h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
    have h' : x c = x c' := by simpa using congrArg (fun c : Cell lam => c.1.1) h
    rw [fx c hc.1, fx c' hc'.1] at h'
    have := finj h'
    exact Subtype.ext (Prod.ext this (hc.1.trans hc'.1.symm))
  · intro c' hc'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
    obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp finj) c'.1.1
    have hac : (a, j) ∈ cells lam := by
      by_contra hn
      have : f a = a := by
        show (if h : (a, j) ∈ cells lam then x ⟨(a, j), h⟩ else a) = a
        rw [dif_neg hn]
      rw [this] at ha
      rw [ha] at hn
      exact hn (hcj c' hc'.1)
    have hxa : x ⟨(a, j), hac⟩ = c'.1.1 := by
      rw [← ha]
      show _ = (if h : (a, j) ∈ cells lam then x ⟨(a, j), h⟩ else a)
      rw [dif_pos hac]
    refine ⟨⟨(a, j), hac⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hxa]; exact hc'.2
    · exact Subtype.ext (Prod.ext hxa hc'.1.symm)

lemma opWord_cons (lam : Fin D → ℕ) (L : Matrix (Fin D) (Fin D) ℂ)
    (Ls : List (Matrix (Fin D) (Fin D) ℂ)) (v : SlotIdx lam → ℂ) :
    opWord lam (L :: Ls) *ᵥ v = dpi lam L *ᵥ (opWord lam Ls *ᵥ v) := by
  simp [opWord, Matrix.mulVec_mulVec]

lemma opWord_nil (lam : Fin D → ℕ) (v : SlotIdx lam → ℂ) : opWord lam [] *ᵥ v = v := by
  simp [opWord]

lemma PE_Elam (μ : Fin D → ℝ) (lam : Fin D → ℕ) (ξ : SlotIdx lam → ℂ) (h : ξ ∈ Elam μ lam) :
    PE μ lam ξ := by
  unfold Elam at h
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨Ls, hLs, rfl⟩ := hu
    induction Ls with
    | nil =>
      rw [opWord_nil]
      exact PE_smul μ lam _ _ ⟨anti_hwVec lam, G2_hwVec μ lam⟩
    | cons L Ls ih =>
      rw [opWord_cons]
      exact PE_dpi μ lam L (hLs L (List.mem_cons_self)) _
        (ih (fun L' h' => hLs L' (List.mem_cons_of_mem _ h')))
  | zero => exact PE_zero μ lam
  | add u v _ _ hu hv => exact PE_add μ lam u v hu hv
  | smul a u _ hu => exact PE_smul μ lam a u hu

def Good (μ : Fin D → ℝ) (lam : Fin D → ℕ) (x : SlotIdx lam) : Prop :=
  (∀ c c' : Cell lam, c.1.2 = c'.1.2 → x c = x c' → c = c') ∧ G2 μ lam x

lemma PE_good (μ : Fin D → ℝ) (lam : Fin D → ℕ) (u : SlotIdx lam → ℂ) (h : PE μ lam u)
    (x : SlotIdx lam) (hx : u x ≠ 0) : Good μ lam x := by
  classical
  refine ⟨?_, h.2 x hx⟩
  intro c c' hcol hxx
  by_contra hne
  have hsw : x ∘ Equiv.swap c c' = x := by
    funext z
    simp only [Function.comp, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hxx]
    · rw [h2, hxx]
    · rfl
  have := h.1 c c' hne hcol x
  rw [hsw] at this
  exact hx (by linear_combination (1/2 : ℂ) * this)

def QK (μ : Fin D → ℝ) (lam : Fin D → ℕ) (k : ℕ) (u : SlotIdx lam → ℂ) : Prop :=
  ∀ x, u x ≠ 0 → ∃ x', Good μ lam x' ∧ (Finset.univ.filter (fun c => x c ≠ x' c)).card ≤ k

lemma QK_mono (μ : Fin D → ℝ) (lam : Fin D → ℕ) {k k' : ℕ} (hk : k ≤ k') (u : SlotIdx lam → ℂ)
    (h : QK μ lam k u) : QK μ lam k' u := by
  intro x hx
  obtain ⟨x', hg, hc⟩ := h x hx
  exact ⟨x', hg, hc.trans hk⟩

lemma QK_dpi (μ : Fin D → ℝ) (lam : Fin D → ℕ) (k : ℕ) (X : Matrix (Fin D) (Fin D) ℂ)
    (u : SlotIdx lam → ℂ) (h : QK μ lam k u) : QK μ lam (k + 1) (dpi lam X *ᵥ u) := by
  classical
  intro x hx
  rw [dpi_mulVec] at hx
  obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hu := right_ne_zero_of_mul hb
  obtain ⟨x', hg, hcard⟩ := h _ hu
  refine ⟨x', hg, ?_⟩
  have hsub : Finset.univ.filter (fun c' => x c' ≠ x' c') ⊆
      insert c (Finset.univ.filter (fun c' => Function.update x c b c' ≠ x' c')) := by
    intro c' hc'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
    by_cases e : c' = c
    · rw [e]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Function.update_of_ne e]; exact hc'
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_insert_le _ _
    _ ≤ k + 1 := by omega

lemma QK_Fk (μ : Fin D → ℝ) (lam : Fin D → ℕ) (k : ℕ) (u : SlotIdx lam → ℂ)
    (h : u ∈ Fk μ lam k) : QK μ lam k u := by
  unfold Fk at h
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨Xs, ξ, hlen, hX, hξ, rfl⟩ := hu
    refine QK_mono μ lam hlen _ ?_
    clear hlen hX
    induction Xs with
    | nil =>
      rw [opWord_nil]
      intro x hx
      exact ⟨x, PE_good μ lam ξ (PE_Elam μ lam ξ hξ) x hx, by simp⟩
    | cons L Ls ih =>
      rw [opWord_cons]
      exact QK_dpi μ lam _ L _ ih
  | zero => intro x hx; exact absurd rfl hx
  | add u v _ _ hu hv =>
    intro x hx
    by_cases h : u x = 0
    · refine hv x ?_
      intro h2; apply hx; simp [h, h2]
    · exact hu x h
  | smul a u _ hu =>
    intro x hx
    refine hu x ?_
    intro h; apply hx; simp [h]

lemma wt_count (lam : Fin D → ℕ) (w : Fin D → ℝ) (u : SlotIdx lam → ℂ)
    (hw : IsWeightVec lam w u) (x : SlotIdx lam) (hx : u x ≠ 0) (i : Fin D) :
    w i = ((Finset.univ.filter (fun c => x c = i)).card : ℝ) := by
  classical
  have h := congrFun (hw.2 i) x
  rw [dpi_mulVec] at h
  have h2 : ∀ c, ∑ b, Matrix.single i i (1:ℂ) (x c) b * u (Function.update x c b) =
      if x c = i then u x else 0 := by
    intro c
    by_cases e : x c = i
    · rw [if_pos e, Finset.sum_eq_single i]
      · have : Function.update x c i = x := by rw [← e]; exact Function.update_eq_self c x
        rw [this]; simp [Matrix.single_apply, e]
      · intro b _ hb
        simp [Matrix.single_apply, Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [if_neg e]
      apply Finset.sum_eq_zero
      intro b _
      simp [Matrix.single_apply, Ne.symm e]
  simp only [h2, Pi.smul_apply, smul_eq_mul] at h
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h
  have := mul_right_cancel₀ hx h
  exact_mod_cast this.symm

lemma count_dist (lam : Fin D → ℕ) (x x' : SlotIdx lam) (i : Fin D) :
    (Finset.univ.filter (fun c => x c = i)).card ≤
      (Finset.univ.filter (fun c => x' c = i)).card +
        (Finset.univ.filter (fun c => x c ≠ x' c)).card := by
  classical
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hc ⊢
  by_cases e : x c = x' c
  · left; rw [← e]; exact hc
  · right; exact e

lemma count_le (μ : Fin D → ℝ) (lam : Fin D → ℕ) (x : SlotIdx lam) (hg : Good μ lam x)
    (i : Fin D) (M : ℕ) (hM : ∀ a, μ a = μ i → lam a ≤ M) :
    (Finset.univ.filter (fun c => x c = i)).card ≤ M := by
  classical
  have : (Finset.univ.filter (fun c => x c = i)).card ≤ (Finset.range M).card := by
    apply Finset.card_le_card_of_injOn (fun c : Cell lam => c.1.2)
    · intro c hc
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
      have h := hg.2 c.1.2 (μ i)
      have hpos : 0 < (Finset.univ.filter
          (fun c' : Cell lam => c'.1.2 = c.1.2 ∧ μ (x c') = μ i)).card :=
        Finset.card_pos.mpr ⟨c, by simp [hc]⟩
      rw [h] at hpos
      obtain ⟨c'', hc''⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc''
      simp only [Finset.coe_range, Set.mem_Iio]
      have := cell_lt' lam c''
      rw [hc''.1] at this
      exact lt_of_lt_of_le this (hM _ hc''.2)
    · intro c hc c' hc' h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
      exact hg.1 c c' h (hc.trans hc'.symm)
  simpa using this

lemma le_count (μ : Fin D → ℝ) (lam : Fin D → ℕ) (x : SlotIdx lam) (hg : Good μ lam x)
    (i : Fin D) (M : ℕ) (hM : ∀ a, μ a = μ i → M ≤ lam a) :
    M ≤ (Finset.univ.filter (fun c => x c = i)).card := by
  classical
  have hsub : Finset.range M ⊆ (Finset.univ.filter (fun c => x c = i)).image
      (fun c : Cell lam => c.1.2) := by
    intro j hj
    have hjM := Finset.mem_range.mp hj
    have hcell : ∀ a, μ a = μ i → (a, j) ∈ cells lam :=
      fun a ha => mem_cells lam a j (lt_of_lt_of_le hjM (hM a ha))
    set T := Finset.univ.filter (fun c : Cell lam => c.1.2 = j ∧ μ (x c) = μ i) with hT
    set B := Finset.univ.filter (fun b : Fin D => μ b = μ i) with hB
    have hBT : B.card ≤ T.card := by
      rw [hT, hg.2 j (μ i)]
      apply Finset.card_le_card_of_injOn
        (fun b => if h : (b, j) ∈ cells lam then (⟨(b, j), h⟩ : Cell lam)
          else ⟨(i, j), hcell i rfl⟩)
      · intro b hb
        simp only [hB, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        rw [dif_pos (hcell b hb)]
        exact ⟨rfl, hb⟩
      · intro b hb b' hb' h
        simp only [hB, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb hb'
        simp only [dif_pos (hcell b hb), dif_pos (hcell b' hb')] at h
        simpa using congrArg (fun c : Cell lam => c.1.1) h
    have himg : T.image x = B := by
      apply Finset.eq_of_subset_of_card_le
      · intro b hb
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hc.2
      · rw [Finset.card_image_of_injOn]
        · exact hBT
        · intro c hc c' hc' h
          simp only [hT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
          exact hg.1 c c' (hc.1.trans hc'.1.symm) h
    have hi : i ∈ T.image x := by
      rw [himg]; simp [hB]
    obtain ⟨c, hc, hci⟩ := Finset.mem_image.mp hi
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact Finset.mem_image.mpr ⟨c, by simp [hci], hc.1⟩
  calc M = (Finset.range M).card := (Finset.card_range M).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le

lemma rank_iff (μ : Fin D → ℝ) (hμ : Antitone μ) (i : Fin D) :
    (i : ℕ) < rankOf μ ↔ 0 < μ i := by
  classical
  unfold rankOf
  constructor
  · intro h
    by_contra hn
    have hsub : (Finset.univ.filter fun j => 0 < μ j) ⊆ Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra hji
      exact hn (lt_of_lt_of_le hj (hμ (not_lt.mp hji)))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have hsub : Finset.Iic i ⊆ (Finset.univ.filter fun j => 0 < μ j) := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_le h (hμ hj)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

lemma avg_bound (B : Finset (Fin D)) (hne : B.Nonempty) (f : Fin D → ℝ) (lo hi : ℝ)
    (h : ∀ a ∈ B, lo ≤ f a ∧ f a ≤ hi) :
    lo ≤ (∑ a ∈ B, f a) / (B.card : ℝ) ∧ (∑ a ∈ B, f a) / (B.card : ℝ) ≤ hi := by
  have hc : (0:ℝ) < B.card := by exact_mod_cast hne.card_pos
  constructor
  · rw [le_div_iff₀ hc]
    have := Finset.card_nsmul_le_sum B f lo (fun a ha => (h a ha).1)
    rw [nsmul_eq_mul] at this; linarith
  · rw [div_le_iff₀ hc]
    have := Finset.sum_le_card_nsmul B f hi (fun a ha => (h a ha).2)
    rw [nsmul_eq_mul] at this; linarith

lemma main_bound (μ : Fin D → ℝ) (hμ : Antitone μ) (α : ℝ) {n : ℕ} (lam : Fin D → ℕ)
    (hlam : lam ∈ typicalSet μ α n) (x : SlotIdx lam) (hg : Good μ lam x) (i : Fin D) :
    |((Finset.univ.filter (fun c => x c = i)).card : ℝ) - blockAvg μ lam i| ≤ 2 * (n : ℝ) ^ α := by
  obtain ⟨_, hrow, htyp⟩ := hlam
  have hnα : (0:ℝ) ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg n) α
  by_cases hi : 0 < μ i
  · have hb : ∀ a, μ a = μ i → |(lam a : ℝ) - n * μ i| ≤ (n : ℝ) ^ α := by
      intro a ha
      have := htyp a ((rank_iff μ hμ a).mpr (ha ▸ hi))
      rwa [ha] at this
    have hup : ((Finset.univ.filter (fun c => x c = i)).card : ℝ) ≤ n * μ i + (n : ℝ) ^ α := by
      have h0 : (0:ℝ) ≤ n * μ i + (n : ℝ) ^ α := by positivity
      have := count_le μ lam x hg i ⌊(n * μ i + (n : ℝ) ^ α : ℝ)⌋₊ (fun a ha => by
        apply Nat.le_floor
        have := abs_le.mp (hb a ha); linarith)
      calc ((Finset.univ.filter (fun c => x c = i)).card : ℝ)
          ≤ (⌊(n * μ i + (n : ℝ) ^ α : ℝ)⌋₊ : ℝ) := by exact_mod_cast this
        _ ≤ _ := Nat.floor_le h0
    have hlo : n * μ i - (n : ℝ) ^ α ≤ ((Finset.univ.filter (fun c => x c = i)).card : ℝ) := by
      have := le_count μ lam x hg i ⌈(n * μ i - (n : ℝ) ^ α : ℝ)⌉₊ (fun a ha => by
        apply Nat.ceil_le.mpr
        have := abs_le.mp (hb a ha); linarith)
      calc n * μ i - (n : ℝ) ^ α ≤ (⌈(n * μ i - (n : ℝ) ^ α : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ _ := by exact_mod_cast this
    have havg : n * μ i - (n : ℝ) ^ α ≤ blockAvg μ lam i ∧
        blockAvg μ lam i ≤ n * μ i + (n : ℝ) ^ α := by
      unfold blockAvg
      rw [if_pos hi]
      apply avg_bound
      · exact ⟨i, by simp⟩
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have := abs_le.mp (hb a ha)
        constructor <;> linarith
    rw [abs_le]; constructor <;> linarith [havg.1, havg.2]
  · have hz : ∀ a, μ a = μ i → lam a ≤ 0 := by
      intro a ha
      have : rankOf μ ≤ (a : ℕ) := by
        by_contra h
        exact hi (ha ▸ (rank_iff μ hμ a).mp (not_le.mp h))
      exact le_of_eq (hrow a this)
    have h0 := count_le μ lam x hg i 0 hz
    have h1 : (Finset.univ.filter (fun c => x c = i)).card = 0 := by omega
    unfold blockAvg
    rw [if_neg hi, h1]
    simp; positivity

lemma blockAvg_congr (μ : Fin D → ℝ) (lam : Fin D → ℕ) (i j : Fin D) (h : μ i = μ j) :
    blockAvg μ lam i = blockAvg μ lam j := by
  unfold blockAvg; rw [h]


lemma sumN (lam : Fin D → ℕ) (x : SlotIdx lam) (A : Finset (Fin D)) :
    ∑ j ∈ A, (Finset.univ.filter (fun c => x c = j)).card =
      (Finset.univ.filter (fun c => x c ∈ A)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := x) (t := A)
    (fun c hc => by simpa using hc)]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact ⟨h ▸ hj, h⟩
  · intro h; exact h.2

lemma rowcard (lam : Fin D → ℕ) (a : Fin D) :
    (Finset.univ.filter (fun c : Cell lam => c.1.1 = a)).card = lam a := by
  classical
  rw [← Finset.card_range (lam a)]
  refine Finset.card_bij (fun c _ => c.1.2) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [Finset.mem_range, ← hc]; exact cell_lt' lam c
  · intro c hc c' hc' h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
    exact Subtype.ext (Prod.ext (hc.trans hc'.symm) h)
  · intro j hj
    exact ⟨⟨(a, j), mem_cells lam a j (Finset.mem_range.mp hj)⟩, by simp, rfl⟩

lemma sumLam (lam : Fin D → ℕ) (A : Finset (Fin D)) :
    ∑ a ∈ A, lam a = (Finset.univ.filter (fun c : Cell lam => c.1.1 ∈ A)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c : Cell lam => c.1.1) (t := A)
    (fun c hc => by simpa using hc)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← rowcard lam a]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact ⟨h ▸ ha, h⟩
  · intro h; exact h.2

lemma colsum (lam : Fin D → ℕ) (P : Cell lam → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ j ∈ Finset.range (∑ i, lam i), (Finset.univ.filter (fun c : Cell lam => c.1.2 = j ∧ P c)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c : Cell lam => c.1.2)
    (t := Finset.range (∑ i, lam i)) (fun c _ => by simpa using cell_lt lam c)]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

lemma blk_eq (μ : Fin D → ℝ) (lam : Fin D → ℕ) (x : SlotIdx lam) (hg : Good μ lam x) (i : Fin D)
    (A : Finset (Fin D)) (hA : ∀ b, b ∈ A ↔ μ b = μ i) :
    ∑ j ∈ A, (Finset.univ.filter (fun c => x c = j)).card = ∑ a ∈ A, lam a := by
  classical
  rw [sumN, sumLam, colsum, colsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := hg.2 j (μ i)
  simp only [hA]
  exact this

lemma blk_le (μ : Fin D → ℝ) (lam : Fin D → ℕ) (hpar : ∀ a b : Fin D, a ≤ b → lam b ≤ lam a)
    (x : SlotIdx lam) (hg : Good μ lam x) (i t : Fin D)
    (A : Finset (Fin D)) (hA : ∀ b, b ∈ A ↔ (μ b = μ i ∧ b ≤ t)) :
    ∑ j ∈ A, (Finset.univ.filter (fun c => x c = j)).card ≤ ∑ a ∈ A, lam a := by
  classical
  rw [sumN, sumLam, colsum, colsum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hall : ∀ a ∈ A, j < lam a
  · have h1 : (Finset.univ.filter (fun c : Cell lam => c.1.2 = j ∧ x c ∈ A)).card ≤ A.card := by
      apply Finset.card_le_card_of_injOn x
      · intro c hc
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
        exact hc.2
      · intro c hc c' hc' h
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
        exact hg.1 c c' (hc.1.trans hc'.1.symm) h
    have h2 : A.card ≤ (Finset.univ.filter (fun c : Cell lam => c.1.2 = j ∧ c.1.1 ∈ A)).card := by
      by_cases hAe : A = ∅
      · simp [hAe]
      obtain ⟨a0, ha0⟩ := Finset.nonempty_iff_ne_empty.mpr hAe
      apply Finset.card_le_card_of_injOn
        (fun b => if h : (b, j) ∈ cells lam then (⟨(b, j), h⟩ : Cell lam)
          else ⟨(a0, j), mem_cells lam a0 j (hall a0 ha0)⟩)
      · intro b hb
        have hb' : b ∈ A := hb
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        rw [dif_pos (mem_cells lam b j (hall b hb'))]
        exact ⟨rfl, hb'⟩
      · intro b hb b' hb' h
        have hb1 : b ∈ A := hb
        have hb2 : b' ∈ A := hb'
        simp only [dif_pos (mem_cells lam b j (hall b hb1)),
          dif_pos (mem_cells lam b' j (hall b' hb2))] at h
        simpa using congrArg (fun c : Cell lam => c.1.1) h
    exact h1.trans h2
  · push Not at hall
    obtain ⟨a0, ha0, hj0⟩ := hall
    have h1 : (Finset.univ.filter (fun c : Cell lam => c.1.2 = j ∧ x c ∈ A)).card ≤
        (Finset.univ.filter (fun c : Cell lam => c.1.2 = j ∧ μ (x c) = μ i)).card := by
      apply Finset.card_le_card
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact ⟨hc.1, ((hA _).mp hc.2).1⟩
    have h2 : (Finset.univ.filter (fun c : Cell lam => c.1.2 = j ∧ μ c.1.1 = μ i)).card ≤
        (Finset.univ.filter (fun c : Cell lam => c.1.2 = j ∧ c.1.1 ∈ A)).card := by
      apply Finset.card_le_card
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨hc.1, (hA _).mpr ⟨hc.2, ?_⟩⟩
      have hlt := cell_lt' lam c
      rw [hc.1] at hlt
      have : c.1.1 < a0 := by
        by_contra hge
        have := hpar a0 c.1.1 (not_lt.mp hge)
        omega
      exact le_of_lt (lt_of_lt_of_le this ((hA a0).mp ha0).2)
    rw [hg.2 j (μ i)] at h1
    exact h1.trans h2

end HJ
end SymBreakQGT

open SymBreakQGT SymBreakQGT.HJ OneHalfDeFinetti

theorem solution {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) {n : ℕ} (lam : Fin D → ℕ) (hlam : lam ∈ OneHalfDeFinetti.Par n D) :
    ∀ wt ∈ Wt lam (Elam μ lam), ∀ i t : Fin D, μ t = μ i →
      (∑ j ∈ Finset.univ.filter (fun j => μ j = μ i ∧ j ≤ t), wt j ≤
        ∑ j ∈ Finset.univ.filter (fun j => μ j = μ i ∧ j ≤ t), (lam j : ℝ)) ∧
      ∑ j ∈ Finset.univ.filter (fun j => μ j = μ i), wt j = blockTotal μ lam i := by
  intro wt hwt i t _
  obtain ⟨u, hu, hw⟩ := hwt
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hw.1
  have hg := PE_good μ lam u (PE_Elam μ lam u hu) x hx
  have hpar : ∀ a b : Fin D, a ≤ b → lam b ≤ lam a := by
    have h' : lam ∈ (Fintype.piFinset fun _ : Fin D => Finset.range (n + 1)).filter
        (fun la => (∀ i j : Fin D, i ≤ j → la j ≤ la i) ∧ ∑ i, la i = n) := hlam
    exact (Finset.mem_filter.mp h').2.1
  constructor
  · rw [Finset.sum_congr rfl (fun j _ => wt_count lam wt u hw x hx j)]
    have := blk_le μ lam hpar x hg i t (Finset.univ.filter (fun j => μ j = μ i ∧ j ≤ t)) (fun b => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    exact_mod_cast this
  · rw [Finset.sum_congr rfl (fun j _ => wt_count lam wt u hw x hx j)]
    have := blk_eq μ lam x hg i (Finset.univ.filter (fun j => μ j = μ i)) (fun b => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    unfold blockTotal
    have e : ∀ (inst : DecidablePred fun j : Fin D => μ j = μ i),
        (∑ j ∈ @Finset.filter _ (fun j => μ j = μ i) inst Finset.univ, (lam j : ℝ)) =
        ∑ j ∈ Finset.univ.filter (fun j => μ j = μ i), (lam j : ℝ) := by
      intro inst
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext b; simp
    rw [e]
    exact_mod_cast this
