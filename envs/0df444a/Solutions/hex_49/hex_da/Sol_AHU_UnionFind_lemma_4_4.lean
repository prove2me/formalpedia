-- Prove2me | solution 1 for AHU.UnionFind.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T15:36:56.271407+00:00
-- url     : https://prove2.me/submissions/1b353c4a-3db5-4749-992c-148be20334cf

import Mathlib
import Definitions.hex_93.hex_e7.Def_AHU_UnionFind_Forest
import Definitions.hex_95.hex_e3.Def_AHU_UnionFind_Algorithm43
import Definitions.hex_5f.hex_fb.Def_AHU_UnionFind_TreeT

open AHU.UnionFind

namespace SolLemma44

/-! ### Arithmetic for the size `N k` of `T'(k)` and leaf count `L k` of `T(k)` -/

def N : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 ^ (k + 1) + 1) * N k + 1

def L : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ (k + 1) * L k

lemma N_pos (k : ℕ) : 0 < N k := by
  induction k with
  | zero => decide
  | succ k ih => simp only [N]; omega

lemma two_pow_le_L (k : ℕ) : 2 ^ k ≤ L k := by
  induction k with
  | zero => simp [L]
  | succ k ih =>
    simp only [L]
    have h1 : 1 ≤ L k := Nat.le_trans (Nat.one_le_two_pow) ih
    exact Nat.le_mul_of_pos_right (2 ^ (k + 1)) h1

lemma N_bound_aux (k : ℕ) (hk : 1 ≤ k) :
    2 ^ k * N k + 4 * L k ≤ 4 * 2 ^ k * L k := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [N, L]
  | succ k hk ih =>
    simp only [N, L]
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hL : 2 ^ k ≤ L k := two_pow_le_L k
    have hmul : (2 * 2 ^ k + 1) * (2 ^ k * N k + 4 * L k) ≤
        (2 * 2 ^ k + 1) * (4 * 2 ^ k * L k) := Nat.mul_le_mul_left _ ih
    rw [hp]
    nlinarith

lemma N_le_four_L (k : ℕ) : N k ≤ 4 * L k := by
  cases k with
  | zero => simp [N, L]
  | succ k =>
    have h := N_bound_aux (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
    nlinarith

/-! ### Tree `T(k)` decomposition and leaf counting -/

lemma tValid_append_singleton (k a : ℕ) (l : List ℕ) :
    TValid (k + 1) (l ++ [a]) ↔ a < 2 ^ (k + 1) ∧ TValid k l := by
  induction l with
  | nil =>
    simp [TValid]
  | cons b t ih =>
    simp only [List.cons_append, TValid, List.length_append, List.length_singleton]
    constructor
    · rintro ⟨hlen, hb, hrest⟩
      rw [ih] at hrest
      refine ⟨hrest.1, by omega, ?_, hrest.2⟩
      have hsub : k + 1 - (t.length + 1) = k - t.length := by omega
      rwa [hsub] at hb
    · rintro ⟨ha, hlen, hb, hrest⟩
      refine ⟨by omega, ?_, ih.mpr ⟨ha, hrest⟩⟩
      have hsub : k + 1 - (t.length + 1) = k - t.length := by omega
      rwa [hsub]

lemma tValid_zero_eq_nil {l : List ℕ} (h : TValid 0 l) : l = [] := by
  cases l with
  | nil => rfl
  | cons a t => simp [TValid] at h

/-- Non-root vertices of `T(k+1)` split uniquely into `(son_index, vertex_of_T(k))`. -/
def splitTVertex {k : ℕ} (x : TVertex (k + 1)) (hx : x.1 ≠ []) :
    Fin (2 ^ (k + 1)) × TVertex k :=
  let a := x.1.getLast hx
  let l := x.1.dropLast
  have hEq : l ++ [a] = x.1 := List.dropLast_append_getLast hx
  have hV : a < 2 ^ (k + 1) ∧ TValid k l := (tValid_append_singleton k a l).mp (by rw [hEq]; exact x.2)
  (⟨a, hV.1⟩, ⟨l, hV.2⟩)

def mkTVertex {k : ℕ} (a : Fin (2 ^ (k + 1))) (y : TVertex k) : TVertex (k + 1) :=
  ⟨y.1 ++ [a.1], (tValid_append_singleton k a.1 y.1).mpr ⟨a.2, y.2⟩⟩

lemma split_mkTVertex {k : ℕ} (a : Fin (2 ^ (k + 1))) (y : TVertex k) :
    splitTVertex (mkTVertex a y) (by simp [mkTVertex]) = (a, y) := by
  apply Prod.ext
  · apply Fin.ext; simp [splitTVertex, mkTVertex]
  · apply Subtype.ext; simp [splitTVertex, mkTVertex, List.dropLast_append_of_ne_nil]

lemma mk_splitTVertex {k : ℕ} (x : TVertex (k + 1)) (hx : x.1 ≠ []) :
    mkTVertex (splitTVertex x hx).1 (splitTVertex x hx).2 = x := by
  apply Subtype.ext
  exact List.dropLast_append_getLast hx

/-- Leaf count of `T(k)` via an explicit `Fin (L k)` enumeration of leaves. -/
def leafEnum : (k : ℕ) → Fin (L k) ≃ {x : TVertex k // IsTLeaf x}
  | 0 =>
    { toFun := fun _ => ⟨⟨[], trivial⟩, rfl⟩
      invFun := fun _ => ⟨0, by decide⟩
      left_inv := fun i => Fin.ext (by have := i.2; simp [L] at this ⊢; omega)
      right_inv := fun ⟨⟨l, hl⟩, _⟩ => by
        have := tValid_zero_eq_nil hl
        subst this; rfl }
  | k + 1 =>
    let ePrev := leafEnum k
    let eProd : Fin (2 ^ (k + 1)) × Fin (L k) ≃ {x : TVertex (k + 1) // IsTLeaf x} :=
      { toFun := fun ⟨a, i⟩ =>
          ⟨mkTVertex a (ePrev i).1, by
            simp only [IsTLeaf, mkTVertex, List.length_append, List.length_singleton]
            have := (ePrev i).2
            simp only [IsTLeaf] at this
            omega⟩
        invFun := fun ⟨x, hx⟩ =>
          have hne : x.1 ≠ [] := by
            intro h
            simp only [IsTLeaf, h, List.length_nil] at hx
            omega
          let p := splitTVertex x hne
          have hleaf : IsTLeaf p.2 := by
            have hEq : p.2.1 ++ [p.1.1] = x.1 := List.dropLast_append_getLast hne
            have hlen : p.2.1.length + 1 = x.1.length := by
              have := congrArg List.length hEq
              simpa using this
            simp only [IsTLeaf] at hx ⊢
            omega
          (p.1, ePrev.symm ⟨p.2, hleaf⟩)
        left_inv := fun ⟨a, i⟩ => by
          ext
          · simp [split_mkTVertex]
          · simp [split_mkTVertex]
        right_inv := fun ⟨x, hx⟩ => by
          have hne : x.1 ≠ [] := by
            intro h
            simp only [IsTLeaf, h, List.length_nil] at hx
            omega
          apply Subtype.ext
          simp only [Equiv.apply_symm_apply]
          exact mk_splitTVertex x hne }
    (finProdFinEquiv.symm).trans eProd

open Classical in
lemma card_leaf_image {k n : ℕ} (e : TVertex k → Fin n) (he : Function.Injective e) :
    (Finset.univ.filter (fun v : Fin n => ∃ x : TVertex k, IsTLeaf x ∧ e x = v)).card = L k := by
  classical
  let f : Fin (L k) → Fin n := fun i => e (leafEnum k i).1
  have hf : Function.Injective f := by
    intro i j hij
    exact (leafEnum k).injective (Subtype.ext (he hij))
  have hset : Finset.univ.filter (fun v : Fin n => ∃ x : TVertex k, IsTLeaf x ∧ e x = v) =
      Finset.univ.image f := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(leafEnum k).symm ⟨x, hx⟩, ?_⟩
      simp [f]
    · rintro ⟨i, rfl⟩
      exact ⟨(leafEnum k i).1, (leafEnum k i).2, rfl⟩
  rw [hset, Finset.card_image_of_injective _ hf, Finset.card_fin]

/-! ### General `Run` utilities: append, determinism for UNIONs, block lifting -/

lemma run_append {n : ℕ} {tie : ℕ → Bool} {m : ℕ} {s s' s'' : State n}
    {σ₁ σ₂ : List (Instr n)} {c₁ c₂ : ℕ}
    (h1 : Run tie m s σ₁ c₁ s')
    (h1len : ∀ ins ∈ σ₁, ins.isUnion = true)
    (h2 : Run tie (m + σ₁.length) s' σ₂ c₂ s'') :
    Run tie m s (σ₁ ++ σ₂) (c₁ + c₂) s'' := by
  induction h1 with
  | nil m s =>
    simpa using h2
  | @cons m m₁ s s₁ s₂ ins rest c c' hstep hrest ih =>
    have hins : ins.isUnion = true := h1len ins (List.mem_cons_self ..)
    have hm1 : m₁ = m + 1 := by
      cases hstep with
      | find => simp [Instr.isUnion] at hins
      | union => rfl
    subst hm1
    have hrest_u : ∀ x ∈ rest, x.isUnion = true := fun x hx => h1len x (List.mem_cons_of_mem _ hx)
    have h2' : Run tie (m + 1 + rest.length) s₂ σ₂ c₂ s'' := by
      have hlen : m + 1 + rest.length = m + (ins :: rest).length := by
        simp only [List.length_cons]; omega
      rwa [hlen]
    have := ih hrest_u h2'
    rw [List.cons_append, Nat.add_assoc]
    exact RunWith.cons hstep this

def UniqueNames {n : ℕ} (s : State n) : Prop :=
  ∀ r₁ r₂ : Fin n, s.father r₁ = none → s.father r₂ = none → s.name r₁ = s.name r₂ → r₁ = r₂

lemma uniqueNames_init (n : ℕ) : UniqueNames (init n) := by
  intro r₁ r₂ _ _ h; exact h

lemma step_union_preserves_uniqueNames {n : ℕ} {tie : ℕ → Bool} {m m' cost : ℕ}
    {s s' : State n} {i j k : Fin n}
    (hu : UniqueNames s) (hstep : Step true tie m s (.union i j k) cost m' s') :
    UniqueNames s' := by
  cases hstep with
  | union hri hrj hne hk =>
    rename_i ri rj
    set p := s.smallLarge ri rj (tie m)
    have hp : (p.1 = ri ∧ p.2 = rj) ∨ (p.1 = rj ∧ p.2 = ri) := by
      dsimp only [p, State.smallLarge]
      split_ifs <;> simp
    intro r₁ r₂ hf₁ hf₂ hname
    have hne1 : r₁ ≠ p.1 := by
      intro heq; subst heq; simp [State.link, Function.update, p] at hf₁
    have hne2 : r₂ ≠ p.1 := by
      intro heq; subst heq; simp [State.link, Function.update, p] at hf₂
    have hsf1 : s.father r₁ = none := by
      simpa [State.link, Function.update, hne1, p] using hf₁
    have hsf2 : s.father r₂ = none := by
      simpa [State.link, Function.update, hne2, p] using hf₂
    by_cases h1 : r₁ = p.2 <;> by_cases h2 : r₂ = p.2
    · exact h1.trans h2.symm
    · exfalso
      have hn1 : s.name r₂ = k := by
        have : k = s.name r₂ := by
          simpa [State.link, Function.update, h1, h2, p] using hname
        exact this.symm
      have hr2 := hk r₂ ⟨hsf2, hn1⟩
      rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · rcases hr2 with rfl | rfl
        · exact hne2 hp1.symm
        · exact h2 hp2.symm
      · rcases hr2 with rfl | rfl
        · exact h2 hp2.symm
        · exact hne2 hp1.symm
    · exfalso
      have hn1 : s.name r₁ = k := by
        simpa [State.link, Function.update, h1, h2, p] using hname
      have hr1 := hk r₁ ⟨hsf1, hn1⟩
      rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · rcases hr1 with rfl | rfl
        · exact hne1 hp1.symm
        · exact h1 hp2.symm
      · rcases hr1 with rfl | rfl
        · exact h1 hp2.symm
        · exact hne1 hp1.symm
    · have hn : s.name r₁ = s.name r₂ := by
        simpa [State.link, Function.update, h1, h2, p] using hname
      exact hu r₁ r₂ hsf1 hsf2 hn

lemma step_union_det {n : ℕ} {tie : ℕ → Bool} {m m₁ m₂ c₁ c₂ : ℕ}
    {s s₁ s₂ : State n} {i j k : Fin n}
    (hu : UniqueNames s)
    (h1 : Step true tie m s (.union i j k) c₁ m₁ s₁)
    (h2 : Step true tie m s (.union i j k) c₂ m₂ s₂) :
    c₁ = c₂ ∧ m₁ = m₂ ∧ s₁ = s₂ := by
  cases h1 with
  | union hri₁ hrj₁ hne₁ hk₁ =>
    rename_i ri₁ rj₁
    cases h2 with
    | union hri₂ hrj₂ hne₂ hk₂ =>
      rename_i ri₂ rj₂
      have hri : ri₁ = ri₂ := hu ri₁ ri₂ hri₁.1 hri₂.1 (hri₁.2.trans hri₂.2.symm)
      have hrj : rj₁ = rj₂ := hu rj₁ rj₂ hrj₁.1 hrj₂.1 (hrj₁.2.trans hrj₂.2.symm)
      subst hri; subst hrj
      exact ⟨rfl, rfl, rfl⟩

lemma run_union_det {n : ℕ} {tie : ℕ → Bool} {m c₁ c₂ : ℕ}
    {s s₁ s₂ : State n} {σ : List (Instr n)}
    (hu : UniqueNames s) (hσ : ∀ ins ∈ σ, ins.isUnion = true)
    (h1 : Run tie m s σ c₁ s₁) (h2 : Run tie m s σ c₂ s₂) :
    c₁ = c₂ ∧ s₁ = s₂ := by
  induction h1 generalizing c₂ s₂ with
  | nil m s =>
    cases h2
    exact ⟨rfl, rfl⟩
  | @cons m m₁ s s' s'' ins rest ca cb hstep hrest ih =>
    cases h2 with
    | cons hstep2 hrest2 =>
      cases ins with
      | find _ =>
        have := hσ _ (List.mem_cons_self ..)
        simp [Instr.isUnion] at this
      | union i j k =>
        obtain ⟨rfl, rfl, rfl⟩ := step_union_det hu hstep hstep2
        have hu' := step_union_preserves_uniqueNames hu hstep
        have hrest_u : ∀ x ∈ rest, x.isUnion = true :=
          fun x hx => hσ x (List.mem_cons_of_mem _ hx)
        obtain ⟨rfl, rfl⟩ := ih hu' hrest_u hrest2
        exact ⟨rfl, rfl⟩

/-! ### Lifting a UNION program into an isolated block of a larger state -/

def mapInstr {m n : ℕ} (φ : Fin m → Fin n) : Instr m → Instr n
  | .union i j k => .union (φ i) (φ j) (φ k)
  | .find i => .find (φ i)

lemma mapInstr_isUnion {m n : ℕ} (φ : Fin m → Fin n) (ins : Instr m) :
    (mapInstr φ ins).isUnion = ins.isUnion := by
  cases ins <;> rfl

structure BlockAgree {m n : ℕ} (φ : Fin m → Fin n) (s_sub : State m) (s : State n) : Prop where
  father_eq : ∀ i : Fin m, s.father (φ i) = (s_sub.father i).map φ
  count_eq : ∀ i : Fin m, s.count (φ i) = s_sub.count i
  name_eq : ∀ i : Fin m, s.name (φ i) = φ (s_sub.name i)
  ext_names : ∀ r : Fin n, s.father r = none → r ∉ Set.range φ → s.name r ∉ Set.range φ

lemma step_block_lift {m n : ℕ} {φ : Fin m → Fin n} (hφ : Function.Injective φ)
    {tie : ℕ → Bool} {t t' cost : ℕ} {s_sub s_sub' : State m} {s : State n} {i j k : Fin m}
    (hag : BlockAgree φ s_sub s)
    (hstep : Step true tie t s_sub (.union i j k) cost t' s_sub') :
    ∃ s' : State n, Step true tie t s (mapInstr φ (.union i j k)) cost t' s' ∧
      BlockAgree φ s_sub' s' ∧
      (∀ v : Fin n, v ∉ Set.range φ →
        s'.father v = s.father v ∧ s'.count v = s.count v ∧ s'.name v = s.name v) := by
  cases hstep with
  | union hri hrj hne hk =>
    rename_i ri rj
    have hri' : s.IsSetRoot (φ i) (φ ri) := by
      refine ⟨?_, ?_⟩
      · rw [hag.father_eq, hri.1]; rfl
      · rw [hag.name_eq, hri.2]
    have hrj' : s.IsSetRoot (φ j) (φ rj) := by
      refine ⟨?_, ?_⟩
      · rw [hag.father_eq, hrj.1]; rfl
      · rw [hag.name_eq, hrj.2]
    have hne' : φ ri ≠ φ rj := fun h => hne (hφ h)
    have hk' : ∀ r : Fin n, s.IsSetRoot (φ k) r → r = φ ri ∨ r = φ rj := by
      intro r hr
      by_cases hmem : r ∈ Set.range φ
      · rcases hmem with ⟨r', rfl⟩
        have hf : s_sub.father r' = none := by
          have := hag.father_eq r'
          rw [hr.1] at this
          cases h : s_sub.father r' with
          | none => rfl
          | some w => simp [h] at this
        have hn : s_sub.name r' = k := hφ (by rw [← hag.name_eq, hr.2])
        rcases hk r' ⟨hf, hn⟩ with rfl | rfl
        · left; rfl
        · right; rfl
      · exfalso
        exact hag.ext_names r hr.1 hmem (hr.2 ▸ ⟨k, rfl⟩)
    have hstep' := Step.union (pc := true) (tie := tie) (m := t) hri' hrj' hne' hk'
    set p := s_sub.smallLarge ri rj (tie t)
    have hSL : s.smallLarge (φ ri) (φ rj) (tie t) = (φ p.1, φ p.2) := by
      simp only [p, State.smallLarge, hag.count_eq]
      split_ifs <;> rfl
    refine ⟨_, hstep', ?_, ?_⟩
    · constructor
      · intro x
        simp only [hSL, State.link, Function.update, p]
        by_cases hx : x = p.1
        · subst hx; simp [p]
        · have hne_x : φ x ≠ φ p.1 := fun h => hx (hφ h)
          simp [hx, hne_x, hag.father_eq, p]
      · intro x
        simp only [hSL, State.link, Function.update, p]
        by_cases hx : x = p.2
        · subst hx; simp [hag.count_eq, p]
        · have hne_x : φ x ≠ φ p.2 := fun h => hx (hφ h)
          simp [hx, hne_x, hag.count_eq, p]
      · intro x
        simp only [hSL, State.link, Function.update, p]
        by_cases hx : x = p.2
        · subst hx; simp [p]
        · have hne_x : φ x ≠ φ p.2 := fun h => hx (hφ h)
          simp [hx, hne_x, hag.name_eq, p]
      · intro r hfr hnot
        have hne1 : r ≠ φ p.1 := fun h => hnot ⟨p.1, h.symm⟩
        have hne2 : r ≠ φ p.2 := fun h => hnot ⟨p.2, h.symm⟩
        simp only [hSL, State.link, Function.update, hne1, hne2] at hfr ⊢
        exact hag.ext_names r hfr hnot
    · intro v hv
      have hne1 : v ≠ φ p.1 := fun h => hv ⟨p.1, h.symm⟩
      have hne2 : v ≠ φ p.2 := fun h => hv ⟨p.2, h.symm⟩
      simp [hSL, State.link, Function.update, hne1, hne2]

lemma run_block_lift {m n : ℕ} {φ : Fin m → Fin n} (hφ : Function.Injective φ)
    {tie : ℕ → Bool} {t cost : ℕ} {s_sub s_sub' : State m} {s : State n}
    {σ : List (Instr m)} (hσ : ∀ ins ∈ σ, ins.isUnion = true)
    (hag : BlockAgree φ s_sub s)
    (hrun : Run tie t s_sub σ cost s_sub') :
    ∃ s' : State n, Run tie t s (σ.map (mapInstr φ)) cost s' ∧
      BlockAgree φ s_sub' s' ∧
      (∀ v : Fin n, v ∉ Set.range φ →
        s'.father v = s.father v ∧ s'.count v = s.count v ∧ s'.name v = s.name v) := by
  induction hrun generalizing s with
  | nil t s_sub =>
    exact ⟨s, RunWith.nil t s, hag, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  | @cons t t' s_sub s1 s2 ins rest c c' hstep hrest ih =>
    cases ins with
    | find _ =>
      have := hσ _ (List.mem_cons_self ..)
      simp [Instr.isUnion] at this
    | union i j k =>
      obtain ⟨s', hstep', hag', hext'⟩ := step_block_lift hφ hag hstep
      have hrest_u : ∀ x ∈ rest, x.isUnion = true :=
        fun x hx => hσ x (List.mem_cons_of_mem _ hx)
      obtain ⟨s'', hrun'', hag'', hext''⟩ := ih hrest_u hag'
      refine ⟨s'', RunWith.cons hstep' hrun'', hag'', ?_⟩
      intro v hv
      obtain ⟨hf1, hc1, hn1⟩ := hext' v hv
      obtain ⟨hf2, hc2, hn2⟩ := hext'' v hv
      exact ⟨hf2.trans hf1, hc2.trans hc1, hn2.trans hn1⟩

/-! ### Helper: `anc` and `IsDesc` under map/preservation -/

lemma anc_map {m n : ℕ} {φ : Fin m → Fin n} {f_sub : Fin m → Option (Fin m)}
    {f : Fin n → Option (Fin n)}
    (hf : ∀ i : Fin m, f (φ i) = (f_sub i).map φ) (i : Fin m) (d : ℕ) :
    anc f (φ i) d = (anc f_sub i d).map φ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [anc, ih]
    cases anc f_sub i d with
    | none => rfl
    | some j => simpa using hf j

lemma isDesc_map {m n : ℕ} {φ : Fin m → Fin n} {f_sub : Fin m → Option (Fin m)}
    {f : Fin n → Option (Fin n)}
    (hf : ∀ i : Fin m, f (φ i) = (f_sub i).map φ) {i j : Fin m}
    (h : IsDesc f_sub i j) : IsDesc f (φ i) (φ j) := by
  rcases h with ⟨d, hd⟩
  exact ⟨d, by rw [anc_map hf, hd]; rfl⟩

lemma anc_step_of_eq {n : ℕ} {f₁ f₂ : Fin n → Option (Fin n)} {v w : Fin n} {d : ℕ}
    (hd : anc f₁ v d = some w)
    (heq : ∀ j < d, ∀ u : Fin n, anc f₁ v j = some u → f₂ u = f₁ u) :
    anc f₂ v d = some w := by
  induction d generalizing w with
  | zero => exact hd
  | succ d ih =>
    simp only [anc] at hd
    cases h : anc f₁ v d with
    | none => simp [h] at hd
    | some u =>
      simp [h] at hd
      have ih' := ih h (fun j hj => heq j (Nat.lt_succ_of_lt hj))
      simp only [anc, ih', Option.bind_some]
      rw [heq d (Nat.lt_succ_self d) u h, hd]

lemma anc_trans {V : Type*} {f : V → Option V} {u v w : V} {d₁ d₂ : ℕ}
    (h1 : anc f u d₁ = some v) (h2 : anc f v d₂ = some w) :
    anc f u (d₁ + d₂) = some w := by
  induction d₂ generalizing w with
  | zero =>
    simp only [anc, Option.some.injEq] at h2
    subst h2; exact h1
  | succ d₂ ih =>
    simp only [anc] at h2
    cases h : anc f v d₂ with
    | none => simp [h] at h2
    | some x =>
      simp [h] at h2
      have := ih h
      rw [← Nat.add_assoc]
      simp [anc, this, h2]

lemma isDesc_trans {V : Type*} {f : V → Option V} {u v w : V}
    (h1 : IsDesc f u v) (h2 : IsDesc f v w) : IsDesc f u w := by
  rcases h1 with ⟨d₁, h1⟩
  rcases h2 with ⟨d₂, h2⟩
  exact ⟨d₁ + d₂, anc_trans h1 h2⟩

lemma isDesc_of_father {V : Type*} {f : V → Option V} {u v : V} (h : f u = some v) :
    IsDesc f u v := ⟨1, h⟩

lemma isDesc_preserved_if_roots_only {n : ℕ} {f₁ f₂ : Fin n → Option (Fin n)} {v r : Fin n}
    (hdesc : IsDesc f₁ v r)
    (heq : ∀ x : Fin n, f₁ x ≠ none → f₂ x = f₁ x) :
    IsDesc f₂ v r := by
  rcases hdesc with ⟨d, hd⟩
  refine ⟨d, anc_step_of_eq hd ?_⟩
  intro j hj u hu
  apply heq u
  intro hnone
  have h1 : anc f₁ v (j + 1) = none := by simp [anc, hu, hnone]
  have hnone_ge : ∀ t, anc f₁ v (j + 1 + t) = none := by
    intro t; induction t with
    | zero => simpa using h1
    | succ t iht => simp [anc, iht]
  have := hnone_ge (d - (j + 1))
  have hidx : j + 1 + (d - (j + 1)) = d := by omega
  rw [hidx, hd] at this
  simp at this

/-! ### Ballast program: merge `{0, ..., m-1}` into a single tree with name `0` -/

def ballastAux (m : ℕ) (hm : 0 < m) : (t : ℕ) → t ≤ m → List (Instr m)
  | 0, _ => []
  | 1, _ => []
  | t + 2, ht =>
    ballastAux m hm (t + 1) (by omega) ++
      [Instr.union ⟨0, hm⟩ ⟨t + 1, by omega⟩ ⟨0, hm⟩]

lemma ballastAux_isUnion (m : ℕ) (hm : 0 < m) (t : ℕ) (ht : t ≤ m) :
    ∀ ins ∈ ballastAux m hm t ht, ins.isUnion = true := by
  induction t with
  | zero => simp [ballastAux]
  | succ t ih =>
    cases t with
    | zero => simp [ballastAux]
    | succ t =>
      intro ins hins
      simp only [ballastAux, List.mem_append, List.mem_singleton] at hins
      rcases hins with h | rfl
      · exact ih (by omega) ins h
      · rfl

lemma ballastAux_run (m : ℕ) (hm : 0 < m) (tie : ℕ → Bool) (m₀ : ℕ) (t : ℕ) (ht1 : 1 ≤ t) (ht : t ≤ m) :
    ∃ (cost : ℕ) (s : State m) (r : Fin m),
      Run tie m₀ (init m) (ballastAux m hm t ht) cost s ∧
      r.1 < t ∧ s.father r = none ∧ s.count r = t ∧ s.name r = ⟨0, hm⟩ ∧
      (∀ v : Fin m, v.1 < t → IsDesc s.father v r) ∧
      (∀ v : Fin m, v.1 < t → v ≠ r → s.father v ≠ none) ∧
      (∀ v : Fin m, t ≤ v.1 → s.father v = none ∧ s.count v = 1 ∧ s.name v = v) := by
  induction t, ht1 using Nat.le_induction with
  | base =>
    refine ⟨0, init m, ⟨0, hm⟩, RunWith.nil m₀ (init m), Nat.zero_lt_one, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro v hv
      have : v = ⟨0, hm⟩ := Fin.ext (by simp; omega)
      subst this; exact ⟨0, rfl⟩
    · intro v hv hne; exfalso; exact hne (Fin.ext (by simp; omega))
    · intro v _; exact ⟨rfl, rfl, rfl⟩
  | succ t ht1 ih =>
    cases t with
    | zero => omega
    | succ t' =>
      obtain ⟨cost, s, r, hrun, hrlt, hfr, hcr, hnr, hdesc, hnonroot, hout⟩ :=
        ih (by omega)
      set u : Fin m := ⟨t' + 1, by omega⟩
      have hu_out := hout u (le_refl _)
      have hne_ru : r ≠ u := fun h => by
        have := congrArg Fin.val h; simp [u] at this; omega
      have hri : s.IsSetRoot ⟨0, hm⟩ r := ⟨hfr, hnr⟩
      have hrj : s.IsSetRoot u u := ⟨hu_out.1, hu_out.2.2⟩
      have hk : ∀ x : Fin m, s.IsSetRoot ⟨0, hm⟩ x → x = r ∨ x = u := by
        intro x hx
        by_cases hlt : x.1 < t' + 1
        · by_cases hxr : x = r
          · left; exact hxr
          · exfalso; exact hnonroot x hlt hxr hx.1
        · have hxout := hout x (by omega)
          have hxname : s.name x = ⟨0, hm⟩ := hx.2
          rw [hxout.2.2] at hxname
          have : x.1 = 0 := congrArg Fin.val hxname
          omega
      have hstep := Step.union (pc := true) (tie := tie)
        (m := m₀ + (ballastAux m hm (t' + 1) (by omega)).length) hri hrj hne_ru hk
      have hrun' := run_append hrun (ballastAux_isUnion m hm (t' + 1) (by omega))
        (RunWith.cons hstep (RunWith.nil _ _))
      set p := s.smallLarge r u (tie (m₀ + (ballastAux m hm (t' + 1) (by omega)).length))
      have hp : (p.1 = r ∧ p.2 = u) ∨ (p.1 = u ∧ p.2 = r) := by
        dsimp only [p, State.smallLarge]; split_ifs <;> simp
      set s' := s.link p.1 p.2 ⟨0, hm⟩
      have hlt_p2 : p.2.1 < t' + 2 := by
        rcases hp with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2, u] <;> omega
      have hne_p12 : p.1 ≠ p.2 := by
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hne_ru, hne_ru.symm]
      refine ⟨cost + (1 + 0), s', p.2, ?_, hlt_p2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [ballastAux] using hrun'
      · simp only [s', State.link, Function.update_of_ne hne_p12.symm]
        rcases hp with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2]; exact hu_out.1
        · rw [h2]; exact hfr
      · simp only [s', State.link, Function.update_self]
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hu_out.2.1, hcr]; omega
        · rw [h1, h2, hu_out.2.1, hcr]
      · simp [s', State.link, Function.update]
      · intro v hv
        have hpres : ∀ x : Fin m, s.father x ≠ none → s'.father x = s.father x := by
          intro x hx
          have hxne : x ≠ p.1 := by
            intro heq; subst heq
            rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hx (h1 ▸ hfr)
            · exact hx (h1 ▸ hu_out.1)
          simp [s', State.link, Function.update, hxne]
        have hp1_to_p2 : IsDesc s'.father p.1 p.2 :=
          isDesc_of_father (by simp [s', State.link, Function.update])
        by_cases hlt : v.1 < t' + 1
        · have hv_r : IsDesc s'.father v r :=
            isDesc_preserved_if_roots_only (hdesc v hlt) hpres
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact isDesc_trans hv_r (h1 ▸ hp1_to_p2)
          · exact h2 ▸ hv_r
        · have hvu : v = u := Fin.ext (by simp [u]; omega)
          subst hvu
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2 ▸ ⟨0, rfl⟩
          · exact h1 ▸ hp1_to_p2
      · intro v hv hnep2
        by_cases hvp1 : v = p.1
        · subst hvp1; simp [s', State.link, Function.update]
        · simp only [s', State.link, Function.update, hvp1, ite_false]
          by_cases hlt : v.1 < t' + 1
          · apply hnonroot v hlt
            intro hvr; subst hvr
            rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hvp1 h1.symm
            · exact hnep2 h2.symm
          · exfalso
            have hvu : v = u := Fin.ext (by simp [u]; omega)
            subst hvu
            rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hnep2 h2.symm
            · exact hvp1 h1.symm
      · intro v hv
        have hne1 : v ≠ p.1 := by
          intro heq; subst heq
          rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1, u] at hv <;> omega
        have hne2 : v ≠ p.2 := by
          intro heq; subst heq; omega
        simp only [s', State.link, Function.update, hne1, hne2, ite_false]
        exact hout v (by omega)

/-! ### Recursive construction of `σ_k` on `Fin (N k)` -/

def shiftSub (k : ℕ) (a : Fin (2 ^ (k + 1))) : Fin (N k) → Fin (N (k + 1)) :=
  fun i => ⟨N k + 1 + a.1 * N k + i.1, by
    simp only [N]
    have ha : a.1 + 1 ≤ 2 ^ (k + 1) := a.2
    have hi : i.1 < N k := i.2
    nlinarith⟩

lemma shiftSub_injective (k : ℕ) (a : Fin (2 ^ (k + 1))) :
    Function.Injective (shiftSub k a) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [shiftSub] at this
  exact Fin.ext (by omega)

lemma shiftSub_disjoint (k : ℕ) {a b : Fin (2 ^ (k + 1))} (hab : a ≠ b) (i j : Fin (N k)) :
    shiftSub k a i ≠ shiftSub k b j := by
  intro h
  have hval := congrArg Fin.val h
  simp only [shiftSub] at hval
  have hne : a.1 ≠ b.1 := fun heq => hab (Fin.ext heq)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (a.1 + 1) * N k ≤ b.1 * N k := Nat.mul_le_mul_right (N k) hlt
    nlinarith [i.2, j.2]
  · have : (b.1 + 1) * N k ≤ a.1 * N k := Nat.mul_le_mul_right (N k) hgt
    nlinarith [i.2, j.2]

lemma shiftSub_ge_ballast (k : ℕ) (a : Fin (2 ^ (k + 1))) (i : Fin (N k)) :
    N k + 1 ≤ (shiftSub k a i).1 := by
  simp only [shiftSub]; omega

lemma decomposeSub (k : ℕ) (v : Fin (N (k + 1))) (hv : N k + 1 ≤ v.1) :
    ∃ (a : Fin (2 ^ (k + 1))) (i : Fin (N k)), v = shiftSub k a i := by
  have hNpos := N_pos k
  have hvlt : v.1 < (2 ^ (k + 1) + 1) * N k + 1 := v.2
  have hsub_lt : v.1 - (N k + 1) < N k * 2 ^ (k + 1) := by
    have hmul : (2 ^ (k + 1) + 1) * N k = N k * 2 ^ (k + 1) + N k := by ring
    omega
  have hdiv_lt : (v.1 - (N k + 1)) / N k < 2 ^ (k + 1) :=
    Nat.div_lt_of_lt_mul hsub_lt
  refine ⟨⟨(v.1 - (N k + 1)) / N k, hdiv_lt⟩,
    ⟨(v.1 - (N k + 1)) % N k, Nat.mod_lt _ hNpos⟩, ?_⟩
  apply Fin.ext
  simp only [shiftSub]
  have hdm := Nat.div_add_mod (v.1 - (N k + 1)) (N k)
  have hcomm : (v.1 - (N k + 1)) / N k * N k = N k * ((v.1 - (N k + 1)) / N k) := Nat.mul_comm _ _
  omega

def subCopiesAux (k : ℕ) (σ_k : List (Instr (N k))) :
    (t : ℕ) → t ≤ 2 ^ (k + 1) → List (Instr (N (k + 1)))
  | 0, _ => []
  | t + 1, ht =>
    subCopiesAux k σ_k t (by omega) ++
      σ_k.map (mapInstr (shiftSub k ⟨t, ht⟩))

def attachAux (k : ℕ) : (t : ℕ) → t ≤ 2 ^ (k + 1) → List (Instr (N (k + 1)))
  | 0, _ => []
  | t + 1, ht =>
    attachAux k t (by omega) ++
      [Instr.union ⟨0, N_pos (k + 1)⟩ (shiftSub k ⟨t, ht⟩ ⟨0, N_pos k⟩) ⟨0, N_pos (k + 1)⟩]

def buildProg : (k : ℕ) → List (Instr (N k))
  | 0 => []
  | k + 1 =>
    ballastAux (N (k + 1)) (N_pos (k + 1)) (N k + 1) (by
      simp only [N]; have := N_pos k; have := Nat.two_pow_pos (k + 1); nlinarith) ++
    subCopiesAux k (buildProg k) (2 ^ (k + 1)) (le_refl _) ++
    attachAux k (2 ^ (k + 1)) (le_refl _)

lemma subCopiesAux_isUnion (k : ℕ) (σ_k : List (Instr (N k)))
    (hσ : ∀ ins ∈ σ_k, ins.isUnion = true) (t : ℕ) (ht : t ≤ 2 ^ (k + 1)) :
    ∀ ins ∈ subCopiesAux k σ_k t ht, ins.isUnion = true := by
  induction t with
  | zero => simp [subCopiesAux]
  | succ t ih =>
    intro ins hins
    simp only [subCopiesAux, List.mem_append, List.mem_map] at hins
    rcases hins with h | ⟨x, hx, rfl⟩
    · exact ih (by omega) ins h
    · rw [mapInstr_isUnion]; exact hσ x hx

lemma attachAux_isUnion (k t : ℕ) (ht : t ≤ 2 ^ (k + 1)) :
    ∀ ins ∈ attachAux k t ht, ins.isUnion = true := by
  induction t with
  | zero => simp [attachAux]
  | succ t ih =>
    intro ins hins
    simp only [attachAux, List.mem_append, List.mem_singleton] at hins
    rcases hins with h | rfl
    · exact ih (by omega) ins h
    · rfl

lemma buildProg_isUnion (k : ℕ) : ∀ ins ∈ buildProg k, ins.isUnion = true := by
  induction k with
  | zero => simp [buildProg]
  | succ k ih =>
    intro ins hins
    simp only [buildProg, List.mem_append] at hins
    rcases hins with (h | h) | h
    · exact ballastAux_isUnion _ _ _ _ ins h
    · exact subCopiesAux_isUnion k (buildProg k) ih _ _ ins h
    · exact attachAux_isUnion k _ _ ins h

/-! ### Main strong induction theorem -/

structure GoodState (k : ℕ) (s : State (N k)) : Prop where
  root_exists : ∃ (r : Fin (N k)) (e : TVertex k → Fin (N k)),
    s.father r = none ∧
    s.count r = N k ∧
    s.name r = ⟨0, N_pos k⟩ ∧
    (∀ v : Fin (N k), IsDesc s.father v r) ∧
    (∀ v : Fin (N k), v ≠ r → s.father v ≠ none) ∧
    e ⟨[], trivial⟩ = r ∧
    Function.Injective e ∧
    (∀ x y : TVertex k, tFather x = some y → s.father (e x) = some (e y))

lemma buildProg_correct (k : ℕ) :
    ∀ (tie : ℕ → Bool) (m₀ : ℕ), ∃ (cost : ℕ) (s : State (N k)),
      Run tie m₀ (init (N k)) (buildProg k) cost s ∧ GoodState k s := by
  induction k with
  | zero =>
    intro tie m₀
    refine ⟨0, init 1, RunWith.nil m₀ (init 1),
      ⟨⟨⟨0, N_pos 0⟩, fun _ => ⟨0, N_pos 0⟩, rfl, rfl, rfl, ?_, ?_, rfl, ?_, ?_⟩⟩⟩
    · intro v; have : v = ⟨0, N_pos 0⟩ := Fin.ext (by have := v.2; simp [N] at this; omega)
      subst this; exact ⟨0, rfl⟩
    · intro v hne; exfalso; exact hne (Fin.ext (by have := v.2; simp [N] at this; omega))
    · intro x y _
      apply Subtype.ext
      rw [tValid_zero_eq_nil x.2, tValid_zero_eq_nil y.2]
    · intro x y hxy
      rcases x with ⟨lx, hlx⟩
      have := tValid_zero_eq_nil hlx
      subst this; simp [tFather] at hxy
  | succ k ih =>
    intro tie m₀
    have hbal_le : N k + 1 ≤ N (k + 1) := by
      simp only [N]; have := N_pos k; have := Nat.two_pow_pos (k + 1); nlinarith
    -- Phase 1: Ballast
    obtain ⟨c1, s1, rB, hrun1, hrB_lt, hfrB, hcrB, hnrB, hdescB, hnonrootB, hout1⟩ :=
      ballastAux_run (N (k + 1)) (N_pos (k + 1)) tie m₀ (N k + 1) (by omega) hbal_le
    set m1 := m₀ + (ballastAux (N (k + 1)) (N_pos (k + 1)) (N k + 1) hbal_le).length
    -- Phase 2: Build 2^(k+1) disjoint copies of T'(k)
    have hphase2 : ∀ (t : ℕ) (ht : t ≤ 2 ^ (k + 1)),
        ∃ (c2 : ℕ) (s2 : State (N (k + 1)))
          (rSub : ∀ a : Fin (2 ^ (k + 1)), a.1 < t → Fin (N k))
          (eSub : ∀ a : Fin (2 ^ (k + 1)), a.1 < t → TVertex k → Fin (N k)),
          Run tie m1 s1 (subCopiesAux k (buildProg k) t ht) c2 s2 ∧
          -- Ballast unchanged
          (∀ v : Fin (N (k + 1)), v.1 < N k + 1 →
            s2.father v = s1.father v ∧ s2.count v = s1.count v ∧ s2.name v = s1.name v) ∧
          -- Built copies a < t
          (∀ (a : Fin (2 ^ (k + 1))) (ha : a.1 < t),
            let ra := shiftSub k a (rSub a ha)
            s2.father ra = none ∧
            s2.count ra = N k ∧
            s2.name ra = shiftSub k a ⟨0, N_pos k⟩ ∧
            (∀ i : Fin (N k), IsDesc s2.father (shiftSub k a i) ra) ∧
            (∀ i : Fin (N k), i ≠ rSub a ha → s2.father (shiftSub k a i) ≠ none) ∧
            eSub a ha ⟨[], trivial⟩ = rSub a ha ∧
            Function.Injective (eSub a ha) ∧
            (∀ x y : TVertex k, tFather x = some y →
              s2.father (shiftSub k a (eSub a ha x)) = some (shiftSub k a (eSub a ha y)))) ∧
          -- Unbuilt copies a ≥ t still fresh
          (∀ (a : Fin (2 ^ (k + 1))), t ≤ a.1 → ∀ i : Fin (N k),
            s2.father (shiftSub k a i) = none ∧
            s2.count (shiftSub k a i) = 1 ∧
            s2.name (shiftSub k a i) = shiftSub k a i) := by
      intro t ht
      induction t with
      | zero =>
        refine ⟨0, s1, fun _ h => absurd h (Nat.not_lt_zero _),
          fun _ h => absurd h (Nat.not_lt_zero _), RunWith.nil m1 s1,
          fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
        intro a _ i
        exact hout1 (shiftSub k a i) (shiftSub_ge_ballast k a i)
      | succ t iht =>
        obtain ⟨c2, s2, rSub, eSub, hrun2, hB2, hBuilt2, hFresh2⟩ := iht (by omega)
        set at_fin : Fin (2 ^ (k + 1)) := ⟨t, ht⟩
        set m2 := m1 + (subCopiesAux k (buildProg k) t (by omega)).length
        obtain ⟨cSub, sSub, hrunSub, ⟨⟨r_new, e_new, hfr_n, hcr_n, hnr_n, hdesc_n, hnonr_n,
          heroot_n, heinj_n, hefat_n⟩⟩⟩ := ih tie m2
        -- Show BlockAgree (shiftSub k at_fin) (init (N k)) s2
        have hag : BlockAgree (shiftSub k at_fin) (init (N k)) s2 := by
          constructor
          · intro i; exact (hFresh2 at_fin (le_refl _) i).1
          · intro i; exact (hFresh2 at_fin (le_refl _) i).2.1
          · intro i; exact (hFresh2 at_fin (le_refl _) i).2.2
          · intro r hfr hnot
            by_cases hltB : r.1 < N k + 1
            · have hBeq := hB2 r hltB
              rw [hBeq.1] at hfr
              have hrrB : r = rB := by
                by_contra hne; exact hnonrootB r hltB hne hfr
              subst hrrB
              rw [hBeq.2.2, hnrB]
              rintro ⟨i, hi⟩
              have := shiftSub_ge_ballast k at_fin i
              rw [hi] at this; simp at this
            · obtain ⟨a', i', rfl⟩ := decomposeSub k r (by omega)
              have ha_ne : a' ≠ at_fin := by
                intro heq; subst heq; exact hnot ⟨i', rfl⟩
              by_cases ha_lt : a'.1 < t
              · have hb := hBuilt2 a' ha_lt
                have hi_eq : i' = rSub a' ha_lt := by
                  by_contra hne; exact hb.2.2.2.2.1 i' hne hfr
                subst hi_eq
                rw [hb.2.2.1]
                rintro ⟨j, hj⟩
                exact shiftSub_disjoint k ha_ne ⟨0, N_pos k⟩ j hj.symm
              · rw [(hFresh2 a' (by omega) i').2.2]
                rintro ⟨j, hj⟩
                exact shiftSub_disjoint k ha_ne i' j hj.symm
        obtain ⟨s2', hrun_lift, hag', hext'⟩ :=
          run_block_lift (shiftSub_injective k at_fin) (buildProg_isUnion k) hag hrunSub
        have hrun2' := run_append hrun2
          (subCopiesAux_isUnion k (buildProg k) (buildProg_isUnion k) t (by omega)) hrun_lift
        let rSub' : ∀ a : Fin (2 ^ (k + 1)), a.1 < t + 1 → Fin (N k) :=
          fun a ha => if h : a.1 < t then rSub a h else r_new
        let eSub' : ∀ a : Fin (2 ^ (k + 1)), a.1 < t + 1 → TVertex k → Fin (N k) :=
          fun a ha => if h : a.1 < t then eSub a h else e_new
        refine ⟨c2 + cSub, s2', rSub', eSub', hrun2', ?_, ?_, ?_⟩
        · intro v hv
          have hnot : v ∉ Set.range (shiftSub k at_fin) := by
            rintro ⟨i, rfl⟩; have := shiftSub_ge_ballast k at_fin i; omega
          have he := hext' v hnot
          have hb := hB2 v hv
          exact ⟨he.1.trans hb.1, he.2.1.trans hb.2.1, he.2.2.trans hb.2.2⟩
        · intro a ha
          by_cases hlt : a.1 < t
          · have ha_ne : a ≠ at_fin := fun h => by
              have := congrArg Fin.val h; simp [at_fin] at this; omega
            have hnot_i : ∀ i : Fin (N k), shiftSub k a i ∉ Set.range (shiftSub k at_fin) := by
              intro i ⟨j, hj⟩; exact shiftSub_disjoint k ha_ne i j hj.symm
            have hb := hBuilt2 a hlt
            have hrf : rSub' a ha = rSub a hlt := dif_pos hlt
            have hef : eSub' a ha = eSub a hlt := dif_pos hlt
            rw [hrf, hef]
            refine ⟨?_, ?_, ?_, ?_, ?_, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, ?_⟩
            · rw [(hext' _ (hnot_i _)).1]; exact hb.1
            · rw [(hext' _ (hnot_i _)).2.1]; exact hb.2.1
            · rw [(hext' _ (hnot_i _)).2.2]; exact hb.2.2.1
            · intro i
              rcases hb.2.2.2.1 i with ⟨d, hd⟩
              refine ⟨d, anc_step_of_eq hd ?_⟩
              intro j hj u hu
              have hu_not : u ∉ Set.range (shiftSub k at_fin) := by
                rintro ⟨i0, rfl⟩
                -- Every vertex in range (shiftSub k at_fin) is a root in s2, so anc cannot continue to ra
                have hfu : s2.father (shiftSub k at_fin i0) = none :=
                  (hFresh2 at_fin (le_refl _) i0).1
                have hnone_ge : ∀ q, anc s2.father (shiftSub k a i) (j + 1 + q) = none := by
                  intro q; induction q with
                  | zero => simp [anc, hu, hfu]
                  | succ q ihq => simp [anc, ← Nat.add_assoc, ihq]
                have := hnone_ge (d - (j + 1))
                have hidx : j + 1 + (d - (j + 1)) = d := by omega
                rw [hidx, hd] at this; simp at this
              exact (hext' u hu_not).1
            · intro i hne
              rw [(hext' _ (hnot_i i)).1]
              exact hb.2.2.2.2.1 i hne
            · intro x y hxy
              rw [(hext' _ (hnot_i _)).1]
              exact hb.2.2.2.2.2.2.2 x y hxy
          · have ha_eq : a = at_fin := Fin.ext (by simp [at_fin]; omega)
            have hrf : rSub' a ha = r_new := dif_neg hlt
            have hef : eSub' a ha = e_new := dif_neg hlt
            rw [hrf, hef, ha_eq]
            refine ⟨?_, ?_, ?_, ?_, ?_, heroot_n, heinj_n, ?_⟩
            · rw [hag'.father_eq, hfr_n]; rfl
            · rw [hag'.count_eq, hcr_n]
            · rw [hag'.name_eq, hnr_n]
            · intro i; exact isDesc_map hag'.father_eq (hdesc_n i)
            · intro i hne
              rw [hag'.father_eq]
              have := hnonr_n i hne
              cases h : sSub.father i with
              | none => exact absurd h this
              | some w => simp
            · intro x y hxy
              rw [hag'.father_eq, hefat_n x y hxy]; rfl
        · intro a ha i
          have ha_ne : a ≠ at_fin := fun h => by
            have := congrArg Fin.val h; simp [at_fin] at this; omega
          have hnot : shiftSub k a i ∉ Set.range (shiftSub k at_fin) := by
            rintro ⟨j, hj⟩; exact shiftSub_disjoint k ha_ne i j hj.symm
          have he := hext' _ hnot
          have hf := hFresh2 a (by omega) i
          exact ⟨he.1.trans hf.1, he.2.1.trans hf.2.1, he.2.2.trans hf.2.2⟩
    obtain ⟨c2, s2, rSub, eSub, hrun2, hB2, hBuilt2, _⟩ := hphase2 (2 ^ (k + 1)) (le_refl _)
    set m2 := m1 + (subCopiesAux k (buildProg k) (2 ^ (k + 1)) (le_refl _)).length
    -- Phase 3: Attach each copy a to rB via UNION(0, shiftSub k a 0, 0)
    have hphase3 : ∀ (t : ℕ) (ht : t ≤ 2 ^ (k + 1)),
        ∃ (c3 : ℕ) (s3 : State (N (k + 1))),
          Run tie m2 s2 (attachAux k t ht) c3 s3 ∧
          s3.father rB = none ∧
          s3.count rB = N k + 1 + t * N k ∧
          s3.name rB = ⟨0, N_pos (k + 1)⟩ ∧
          (∀ v : Fin (N (k + 1)), v.1 < N k + 1 → v ≠ rB → s3.father v = s2.father v) ∧
          (∀ a : Fin (2 ^ (k + 1)), ∀ i : Fin (N k), i ≠ rSub a a.2 →
            s3.father (shiftSub k a i) = s2.father (shiftSub k a i)) ∧
          (∀ (a : Fin (2 ^ (k + 1))), a.1 < t →
            s3.father (shiftSub k a (rSub a a.2)) = some rB) ∧
          (∀ (a : Fin (2 ^ (k + 1))), t ≤ a.1 →
            s3.father (shiftSub k a (rSub a a.2)) = none ∧
            s3.count (shiftSub k a (rSub a a.2)) = N k ∧
            s3.name (shiftSub k a (rSub a a.2)) = shiftSub k a ⟨0, N_pos k⟩) := by
      intro t ht
      induction t with
      | zero =>
        refine ⟨0, s2, RunWith.nil m2 s2, ?_, ?_, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl,
          fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
        · rw [(hB2 rB hrB_lt).1, hfrB]
        · rw [(hB2 rB hrB_lt).2.1, hcrB]; omega
        · rw [(hB2 rB hrB_lt).2.2, hnrB]
        · intro a _
          have hb := hBuilt2 a a.2
          exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
      | succ t iht =>
        obtain ⟨c3, s3, hrun3, hfrB3, hcrB3, hnrB3, hB3, hSubInt3, hAtt3, hUnatt3⟩ :=
          iht (by omega)
        set at_fin : Fin (2 ^ (k + 1)) := ⟨t, ht⟩
        set ra := shiftSub k at_fin (rSub at_fin at_fin.2)
        have hua := hUnatt3 at_fin (le_refl _)
        have hne_rB_ra : rB ≠ ra := by
          intro h; have := shiftSub_ge_ballast k at_fin (rSub at_fin at_fin.2)
          dsimp only [ra] at h; rw [← h] at this; omega
        have hri : s3.IsSetRoot ⟨0, N_pos (k + 1)⟩ rB := ⟨hfrB3, hnrB3⟩
        have hrj : s3.IsSetRoot (shiftSub k at_fin ⟨0, N_pos k⟩) ra := ⟨hua.1, hua.2.2⟩
        have hk : ∀ x : Fin (N (k + 1)), s3.IsSetRoot ⟨0, N_pos (k + 1)⟩ x → x = rB ∨ x = ra := by
          intro x hx
          by_cases hltB : x.1 < N k + 1
          · by_cases hxrB : x = rB
            · left; exact hxrB
            · exfalso
              have hfx := hB3 x hltB hxrB
              have hxf : s3.father x = none := hx.1
              rw [hfx, (hB2 x hltB).1] at hxf
              exact hnonrootB x hltB hxrB hxf
          · obtain ⟨a', i', rfl⟩ := decomposeSub k x (by omega)
            exfalso
            by_cases hi : i' = rSub a' a'.2
            · subst hi
              by_cases ha_lt : a'.1 < t
              · have h1 := hx.1; rw [hAtt3 a' ha_lt] at h1; simp at h1
              · have h2 := hx.2; rw [(hUnatt3 a' (by omega)).2.2] at h2
                have := shiftSub_ge_ballast k a' ⟨0, N_pos k⟩
                rw [h2] at this; simp at this
            · have h1 := hx.1; rw [hSubInt3 a' i' hi] at h1
              exact (hBuilt2 a' a'.2).2.2.2.2.1 i' hi h1
        have hstep := Step.union (pc := true) (tie := tie)
          (m := m2 + (attachAux k t (by omega)).length) hri hrj hne_rB_ra hk
        have hrun3' := run_append hrun3 (attachAux_isUnion k t (by omega))
          (RunWith.cons hstep (RunWith.nil _ _))
        -- Crucial: s3.count ra = N k < N k + 1 + t * N k = s3.count rB, so NO TIE!
        have hSL : s3.smallLarge rB ra (tie (m2 + (attachAux k t (by omega)).length)) = (ra, rB) := by
          dsimp only [ra]
          simp only [State.smallLarge, hcrB3, hua.2.1]
          have h1 : ¬ (N k + 1 + t * N k < N k) := by omega
          have h2 : N k < N k + 1 + t * N k := by omega
          simp [h1, h2]
        refine ⟨c3 + (1 + 0), s3.link ra rB ⟨0, N_pos (k + 1)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [attachAux, hSL] using hrun3'
        · simp [State.link, Function.update, hne_rB_ra, hfrB3]
        · dsimp only [ra]
          simp only [State.link, Function.update_self, hcrB3, hua.2.1]; ring
        · simp [State.link, Function.update]
        · intro v hv hne
          have hne_ra : v ≠ ra := by
            intro h; subst h; have := shiftSub_ge_ballast k at_fin (rSub at_fin at_fin.2); omega
          simp [State.link, Function.update, hne_ra, hB3 v hv hne]
        · intro a i hi
          have hne_ra : shiftSub k a i ≠ ra := by
            intro h
            by_cases ha : a = at_fin
            · subst ha; exact hi (shiftSub_injective k at_fin h)
            · exact shiftSub_disjoint k ha i (rSub at_fin at_fin.2) h
          simp [State.link, Function.update, hne_ra, hSubInt3 a i hi]
        · intro a ha
          by_cases hlt : a.1 < t
          · have ha_ne : a ≠ at_fin := fun h => by
              have := congrArg Fin.val h; simp [at_fin] at this; omega
            have hne_ra : shiftSub k a (rSub a a.2) ≠ ra :=
              shiftSub_disjoint k ha_ne _ _
            simp [State.link, Function.update, hne_ra, hAtt3 a hlt]
          · have ha_eq : a = at_fin := Fin.ext (by simp [at_fin]; omega)
            subst ha_eq
            simp [State.link, Function.update, ra]
        · intro a ha
          have ha_ne : a ≠ at_fin := fun h => by
            have := congrArg Fin.val h; simp [at_fin] at this; omega
          have hne_ra : shiftSub k a (rSub a a.2) ≠ ra :=
            shiftSub_disjoint k ha_ne _ _
          have hne_rB : shiftSub k a (rSub a a.2) ≠ rB := by
            intro h; have := shiftSub_ge_ballast k a (rSub a a.2); rw [h] at this; omega
          simp only [State.link, Function.update, hne_ra, hne_rB, ite_false]
          exact hUnatt3 a (by omega)
    obtain ⟨c3, s3, hrun3, hfrB3, hcrB3, hnrB3, hB3, hSubInt3, hAtt3, _⟩ :=
      hphase3 (2 ^ (k + 1)) (le_refl _)
    -- Combine all 3 phases into one Run of `buildProg (k + 1)`
    have hrun12 := run_append hrun1
      (ballastAux_isUnion _ _ _ _) hrun2
    have hrun12_u : ∀ ins ∈ ballastAux (N (k + 1)) (N_pos (k + 1)) (N k + 1) hbal_le ++
        subCopiesAux k (buildProg k) (2 ^ (k + 1)) (le_refl _), ins.isUnion = true := by
      intro ins hins
      simp only [List.mem_append] at hins
      rcases hins with h | h
      · exact ballastAux_isUnion _ _ _ _ ins h
      · exact subCopiesAux_isUnion k (buildProg k) (buildProg_isUnion k) _ _ ins h
    have hrun_all : Run tie m₀ (init (N (k + 1))) (buildProg (k + 1)) ((c1 + c2) + c3) s3 := by
      apply run_append hrun12 hrun12_u
      have hm : m₀ + (ballastAux (N (k + 1)) (N_pos (k + 1)) (N k + 1) hbal_le ++
          subCopiesAux k (buildProg k) (2 ^ (k + 1)) (le_refl _)).length = m2 := by
        simp only [m2, m1, List.length_append, Nat.add_assoc]
      rwa [hm]
    -- Define the embedding e : TVertex (k + 1) → Fin (N (k + 1))
    let e : TVertex (k + 1) → Fin (N (k + 1)) := fun x =>
      if hx : x.1 = [] then rB
      else
        let p := splitTVertex x hx
        shiftSub k p.1 (eSub p.1 p.1.2 p.2)
    have hcount_eq : N k + 1 + 2 ^ (k + 1) * N k = N (k + 1) := by
      simp only [N]; ring
    refine ⟨(c1 + c2) + c3, s3, hrun_all, ⟨⟨rB, e, hfrB3, hcrB3.trans hcount_eq, hnrB3,
      ?_, ?_, ?_, ?_, ?_⟩⟩⟩
    · -- Every vertex v is a descendant of rB
      intro v
      by_cases hltB : v.1 < N k + 1
      · have hv_desc : IsDesc s1.father v rB := hdescB v hltB
        rcases hv_desc with ⟨d, hd⟩
        refine ⟨d, anc_step_of_eq hd ?_⟩
        intro j hj u hu
        have hu_ne : u ≠ rB := by
          intro h; subst h
          have hnone_ge : ∀ q, anc s1.father v (j + 1 + q) = none := by
            intro q; induction q with
            | zero => simp [anc, hu, hfrB]
            | succ q ihq => simp [anc, ← Nat.add_assoc, ihq]
          have := hnone_ge (d - (j + 1))
          have hidx : j + 1 + (d - (j + 1)) = d := by omega
          rw [hidx, hd] at this; simp at this
        have hu_lt : u.1 < N k + 1 := by
          by_contra hge
          have hfu := (hout1 u (by omega)).1
          have hnone_ge : ∀ q, anc s1.father v (j + 1 + q) = none := by
            intro q; induction q with
            | zero => simp [anc, hu, hfu]
            | succ q ihq => simp [anc, ← Nat.add_assoc, ihq]
          have := hnone_ge (d - (j + 1))
          have hidx : j + 1 + (d - (j + 1)) = d := by omega
          rw [hidx, hd] at this; simp at this
        rw [hB3 u hu_lt hu_ne, (hB2 u hu_lt).1]
      · obtain ⟨a', i', rfl⟩ := decomposeSub k v (by omega)
        have hdesc_a := (hBuilt2 a' a'.2).2.2.2.1 i'
        have hdesc_s3 : IsDesc s3.father (shiftSub k a' i') (shiftSub k a' (rSub a' a'.2)) := by
          apply isDesc_preserved_if_roots_only hdesc_a
          intro x hx
          by_cases hlt : x.1 < N k + 1
          · have hxrB : x ≠ rB := by
              intro h; rw [h, (hB2 rB hrB_lt).1] at hx; exact hx hfrB
            exact hB3 x hlt hxrB
          · obtain ⟨ax, ix, rfl⟩ := decomposeSub k x (by omega)
            have hne_ix : ix ≠ rSub ax ax.2 := by
              intro h; subst h; exact hx (hBuilt2 ax ax.2).1
            exact hSubInt3 ax ix hne_ix
        exact isDesc_trans hdesc_s3 (isDesc_of_father (hAtt3 a' a'.2))
    · -- No other roots
      intro v hne
      by_cases hltB : v.1 < N k + 1
      · rw [hB3 v hltB hne, (hB2 v hltB).1]
        exact hnonrootB v hltB hne
      · obtain ⟨a', i', rfl⟩ := decomposeSub k v (by omega)
        by_cases hi : i' = rSub a' a'.2
        · subst hi; rw [hAtt3 a' a'.2]; simp
        · rw [hSubInt3 a' i' hi]
          exact (hBuilt2 a' a'.2).2.2.2.2.1 i' hi
    · -- e [] = rB
      simp [e]
    · -- Function.Injective e
      intro x y hxy
      simp only [e] at hxy
      by_cases hx : x.1 = [] <;> by_cases hy : y.1 = []
      · exact Subtype.ext (hx.trans hy.symm)
      · exfalso
        rw [dif_pos hx, dif_neg hy] at hxy
        have := shiftSub_ge_ballast k (splitTVertex y hy).1
          (eSub (splitTVertex y hy).1 (splitTVertex y hy).1.2 (splitTVertex y hy).2)
        rw [← hxy] at this; omega
      · exfalso
        rw [dif_neg hx, dif_pos hy] at hxy
        have := shiftSub_ge_ballast k (splitTVertex x hx).1
          (eSub (splitTVertex x hx).1 (splitTVertex x hx).1.2 (splitTVertex x hx).2)
        rw [hxy] at this; omega
      · rw [dif_neg hx, dif_neg hy] at hxy
        have ha : (splitTVertex x hx).1 = (splitTVertex y hy).1 := by
          by_contra hne
          exact shiftSub_disjoint k hne _ _ hxy
        have hsub : eSub (splitTVertex x hx).1 (splitTVertex x hx).1.2 (splitTVertex x hx).2 =
            eSub (splitTVertex x hx).1 (splitTVertex x hx).1.2 (splitTVertex y hy).2 := by
          apply shiftSub_injective k (splitTVertex x hx).1
          rw [hxy, ha]
        have hv : (splitTVertex x hx).2 = (splitTVertex y hy).2 :=
          (hBuilt2 _ _).2.2.2.2.2.2.1 hsub
        rw [← mk_splitTVertex x hx, ← mk_splitTVertex y hy, ha, hv]
    · -- Father preservation
      intro x y hxy
      rcases x with ⟨lx, hlx⟩
      cases lx with
      | nil => simp [tFather] at hxy
      | cons b t =>
        simp only [tFather] at hxy
        cases hxy
        have hne_x : (b :: t) ≠ [] := List.cons_ne_nil b t
        cases t with
        | nil =>
          -- x = [b], y = []
          have hb_lt : b < 2 ^ (k + 1) := by simpa [TValid] using hlx
          let xb : TVertex (k + 1) := ⟨[b], hlx⟩
          have hsp : splitTVertex xb hne_x = (⟨b, hb_lt⟩, ⟨[], trivial⟩) := by
            simp [splitTVertex, xb]
          have hex : e xb = shiftSub k ⟨b, hb_lt⟩ (rSub ⟨b, hb_lt⟩ hb_lt) := by
            dsimp only [e]
            rw [dif_neg hne_x, hsp]
            dsimp only
            rw [(hBuilt2 ⟨b, hb_lt⟩ hb_lt).2.2.2.2.2.1]
          have hey : e ⟨[], hlx.2.2⟩ = rB := by simp [e]
          change s3.father (e xb) = some (e ⟨[], hlx.2.2⟩)
          rw [hex, hey]
          exact hAtt3 ⟨b, hb_lt⟩ hb_lt
        | cons b' t' =>
          -- x = b :: b' :: t', y = b' :: t'
          have hne_y : (b' :: t') ≠ [] := List.cons_ne_nil b' t'
          set px := splitTVertex ⟨b :: b' :: t', hlx⟩ hne_x
          set py := splitTVertex ⟨b' :: t', hlx.2.2⟩ hne_y
          have ha_eq : px.1 = py.1 := by
            apply Fin.ext
            simp [px, py, splitTVertex]
          have htf : tFather px.2 = some py.2 := by
            simp only [px, py, splitTVertex, List.dropLast_cons_of_ne_nil hne_y, tFather]
          have hex : e ⟨b :: b' :: t', hlx⟩ = shiftSub k px.1 (eSub px.1 px.1.2 px.2) := by
            simp [e, hne_x, px]
          have hey : e ⟨b' :: t', hlx.2.2⟩ = shiftSub k px.1 (eSub px.1 px.1.2 py.2) := by
            simp [e, hne_y, py, ha_eq]
          have hne_root : eSub px.1 px.1.2 px.2 ≠ rSub px.1 px.1.2 := by
            intro heq
            have hroot := (hBuilt2 px.1 px.1.2).2.2.2.2.2.1
            have hpx2 : px.2 = ⟨[], trivial⟩ :=
              (hBuilt2 px.1 px.1.2).2.2.2.2.2.2.1 (heq.trans hroot.symm)
            rw [hpx2] at htf
            simp [tFather] at htf
          rw [hex, hey, hSubInt3 px.1 _ hne_root]
          exact (hBuilt2 px.1 px.1.2).2.2.2.2.2.2.2 px.2 py.2 htf

end SolLemma44

open Classical in
theorem solution (k : ℕ) :
    ∃ (n : ℕ) (σ : List (Instr n)), (∀ ins ∈ σ, ins.isUnion = true) ∧
      ∀ tie : ℕ → Bool, (∃ (cost : ℕ) (s : State n), Run tie 0 (init n) σ cost s) ∧
        ∀ (cost : ℕ) (s : State n), Run tie 0 (init n) σ cost s →
          ∃ (r : Fin n) (e : TVertex k → Fin n), s.father r = none ∧ Function.Injective e ∧
            (∀ x y : TVertex k, tFather x = some y → s.father (e x) = some (e y)) ∧
            (∀ x : TVertex k, IsDesc s.father (e x) r) ∧
            (treeVerts s.father r).card ≤
              4 * (Finset.univ.filter (fun v : Fin n => ∃ x : TVertex k, IsTLeaf x ∧ e x = v)).card := by
  refine ⟨SolLemma44.N k, SolLemma44.buildProg k, SolLemma44.buildProg_isUnion k, ?_⟩
  intro tie
  obtain ⟨c0, s0, hrun0, ⟨⟨r, e, hfr, _, _, hdesc, _, _, heinj, hefat⟩⟩⟩ :=
    SolLemma44.buildProg_correct k tie 0
  refine ⟨⟨c0, s0, hrun0⟩, ?_⟩
  intro cost s hrun
  obtain ⟨_, rfl⟩ := SolLemma44.run_union_det (SolLemma44.uniqueNames_init _)
    (SolLemma44.buildProg_isUnion k) hrun hrun0
  refine ⟨r, e, hfr, heinj, hefat, fun x => hdesc (e x), ?_⟩
  rw [SolLemma44.card_leaf_image e heinj]
  calc (treeVerts s.father r).card
      ≤ (Finset.univ : Finset (Fin (SolLemma44.N k))).card := Finset.card_le_univ _
    _ = SolLemma44.N k := Finset.card_fin _
    _ ≤ 4 * SolLemma44.L k := SolLemma44.N_le_four_L k
