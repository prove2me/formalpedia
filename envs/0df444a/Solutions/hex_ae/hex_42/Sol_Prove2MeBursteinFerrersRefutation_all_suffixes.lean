-- Prove2me | solution 1 for Prove2MeBursteinFerrersRefutation.all_suffixes
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:26:05.754394+00:00
-- url     : https://prove2.me/submissions/12a0ff88-15b2-4c7c-844a-134ddd472695

import Definitions.hex_57.hex_b6.Def_Prove2MeBursteinFerrersRefutation

open Prove2MeBursteinFerrersRefutation

open scoped BigOperators

lemma m117_gap {m N : ℕ} (ρ : Fin m → Fin N) (hρ : StrictMono ρ) :
    ∀ d (i j : Fin m), j.val = i.val + d → (ρ i).val + d ≤ (ρ j).val := by
  intro d
  induction d with
  | zero => intro i j h; have : i = j := Fin.ext (by omega); subst this; simp
  | succ d ih =>
    intro i j h
    have hlt : i.val + d < m := by omega
    have h1 := ih i ⟨i.val + d, hlt⟩ rfl
    have h2 : (ρ ⟨i.val+d, hlt⟩) < ρ j := hρ (by rw [Fin.lt_def]; simp; omega)
    rw [Fin.lt_def] at h2
    omega

def m117T (N c n : ℕ) : Finset (Fin n → Fin N) :=
  Finset.univ.filter (fun f => Function.Injective f ∧ ∀ j : Fin n, (f j).val < c + (n - 1 - j.val))

lemma m117_card_lt (N M : ℕ) (h : M ≤ N) :
    (Finset.univ.filter (fun x : Fin N => x.val < M)).card = M := by
  have : Finset.univ.filter (fun x : Fin N => x.val < M) =
      (Finset.univ : Finset (Fin M)).map (Fin.castLEEmb h) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩; simp
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma m117_Tcard (N c : ℕ) : ∀ n, c + n ≤ N + 1 → (m117T N c n).card = c ^ n := by
  intro n
  induction n with
  | zero =>
    intro _
    have : m117T N c 0 = Finset.univ := by
      ext f; simp [m117T, Function.Injective]
    rw [this]; simp
  | succ n ih =>
    intro hn
    rw [Finset.card_eq_sum_card_fiberwise (f := Fin.tail) (t := m117T N c n)]
    · have hfib : ∀ g ∈ m117T N c n,
          ((m117T N c (n+1)).filter (fun f => Fin.tail f = g)).card = c := by
        intro g hg
        simp only [m117T, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        let A := (Finset.univ.filter (fun x : Fin N => x.val < c + n)) \ (Finset.univ.image g)
        have hA : A.card = c := by
          have hsub : Finset.univ.image g ⊆ Finset.univ.filter (fun x : Fin N => x.val < c + n) := by
            intro x hx
            simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
            obtain ⟨j, rfl⟩ := hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := hg.2 j; omega
          simp only [A]
          rw [Finset.card_sdiff_of_subset hsub, m117_card_lt N (c+n) (by omega),
            Finset.card_image_of_injective _ hg.1, Finset.card_univ, Fintype.card_fin]
          omega
        have : (m117T N c (n+1)).filter (fun f => Fin.tail f = g) =
            A.image (fun x => (Fin.cons x g : Fin (n+1) → Fin N)) := by
          ext f
          simp only [m117T, Finset.mem_filter, Finset.mem_univ, true_and, 
            A, Finset.mem_sdiff, Finset.mem_image, not_exists]
          constructor
          · rintro ⟨⟨hinj, hb⟩, ht⟩
            refine ⟨f 0, ⟨?_, ?_⟩, ?_⟩
            · have := hb 0; simpa using this
            · intro j hj
              have : f j.succ = f 0 := by rw [← hj, ← ht]; rfl
              exact Fin.succ_ne_zero j (hinj this)
            · rw [← ht]; exact Fin.cons_self_tail f
          · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · rw [Fin.cons_injective_iff]
              refine ⟨?_, hg.1⟩
              rintro ⟨j, hj⟩; exact hx2 j hj
            · intro j
              refine Fin.cases ?_ ?_ j
              · simp; omega
              · intro j; simp only [Fin.cons_succ, Fin.val_succ]; have := hg.2 j; omega
            · rfl
        rw [this, Finset.card_image_of_injective _ (fun x y h => by simpa using congrFun h 0), hA]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ih (by omega), pow_succ]
    · intro f hf
      simp only [m117T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hf ⊢
      refine ⟨fun a b h => Fin.succ_injective _ (hf.1 h), fun j => ?_⟩
      have := hf.2 j.succ
      simp only [Fin.tail, Fin.val_succ] at this ⊢
      omega

open Classical in
noncomputable def m117S (k : ℕ) : Finset (Perm (2*k+4)) :=
  Finset.univ.filter (fun p => Traversal k p ∧ EmptyDescentTops k p)

def m117F (k : ℕ) (p : Perm (2*k+4)) : Fin (k+1) → Fin (2*k+4) :=
  fun t => p ⟨k+3+t.val, by omega⟩

lemma m117_width_last (k t : ℕ) (h : k+3+t < 2*k+4) :
    width k ⟨k+3+t, h⟩ = 2*k+3-t := by
  simp only [width]; rw [if_neg (by omega)]; omega

lemma m117_width_ge (k : ℕ) (i : Fin (2*k+4)) : k+3 ≤ width k i := by
  simp only [width]; split_ifs <;> omega

lemma m117_F_mem (k : ℕ) (p : Perm (2*k+4)) (hp : p ∈ m117S k) :
    m117F k p ∈ m117T (2*k+4) (k+3) (k+1) := by
  simp only [m117S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  simp only [m117T, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun a b h => ?_, fun t => ?_⟩
  · have := p.injective h
    simp only [Fin.mk.injEq] at this
    exact Fin.ext (by omega)
  · have h1 := hp.1 ⟨k+3+t.val, by omega⟩
    rw [m117_width_last] at h1
    simp only [m117F]; omega

lemma m117_F_inj (k : ℕ) (p q : Perm (2*k+4)) (hp : p ∈ m117S k) (hq : q ∈ m117S k)
    (h : m117F k p = m117F k q) : p = q := by
  simp only [m117S, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  let a : Fin (k+3) → Fin (2*k+4) := fun i => p ⟨i.val, by omega⟩
  let b : Fin (k+3) → Fin (2*k+4) := fun i => q ⟨i.val, by omega⟩
  have ha : StrictMono a := fun i j hij => hp.2 _ _ (by rw [Fin.lt_def] at hij ⊢; exact hij) j.isLt
  have hb : StrictMono b := fun i j hij => hq.2 _ _ (by rw [Fin.lt_def] at hij ⊢; exact hij) j.isLt
  have hlast : ∀ x : Fin (2*k+4), k+3 ≤ x.val → p x = q x := by
    intro x hx
    have := congrFun h ⟨x.val - (k+3), by omega⟩
    simp only [m117F] at this
    have e : (⟨k+3+(x.val-(k+3)), by omega⟩ : Fin (2*k+4)) = x := Fin.ext (by simp; omega)
    rwa [e] at this
  -- range characterization
  have hrange : ∀ (r : Perm (2*k+4)) (v : Fin (2*k+4)),
      v ∈ Set.range (fun i : Fin (k+3) => r ⟨i.val, by omega⟩) ↔ k+3 > (r.symm v).val := by
    intro r v
    constructor
    · rintro ⟨i, rfl⟩; simp
    · intro hv; exact ⟨⟨(r.symm v).val, hv⟩, by simp⟩
  have hsymm : ∀ v, k+3 > (p.symm v).val ↔ k+3 > (q.symm v).val := by
    intro v
    constructor
    · intro hv
      by_contra hc
      have := hlast (q.symm v) (by omega)
      simp only [Equiv.apply_symm_apply] at this
      have : p.symm v = q.symm v := by
        rw [Equiv.symm_apply_eq]; first | exact this | exact this.symm
      omega
    · intro hv
      by_contra hc
      have := hlast (p.symm v) (by omega)
      simp only [Equiv.apply_symm_apply] at this
      have : q.symm v = p.symm v := by
        rw [Equiv.symm_apply_eq]; first | exact this | exact this.symm
      omega
  have hab : a = b := by
    rw [← ha.range_inj hb]
    ext v
    rw [hrange p v, hrange q v]; exact hsymm v
  ext x
  by_cases hx : x.val < k+3
  · have := congrFun hab ⟨x.val, hx⟩
    simp only [a, b] at this
    rw [this]
  · rw [hlast x (by omega)]

lemma m117_F_surj (k : ℕ) (f : Fin (k+1) → Fin (2*k+4)) (hf : f ∈ m117T (2*k+4) (k+3) (k+1)) :
    ∃ p ∈ m117S k, m117F k p = f := by
  classical
  simp only [m117T, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  let C : Finset (Fin (2*k+4)) := (Finset.univ.image f)ᶜ
  have hC : C.card = k+3 := by
    simp only [C, Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ hf.1,
      Finset.card_univ]
    omega
  let e := C.orderEmbOfFin hC
  have heC : ∀ i, e i ∈ C := fun i => C.orderEmbOfFin_mem hC i
  let pf : Fin (2*k+4) → Fin (2*k+4) := fun i =>
    if h : i.val < k+3 then e ⟨i.val, h⟩ else f ⟨i.val - (k+3), by omega⟩
  have hpf : Function.Injective pf := by
    intro x y hxy
    simp only [pf] at hxy
    split_ifs at hxy with h1 h2 h2
    · have := e.injective hxy; simp at this; exact Fin.ext this
    · exfalso; have := heC ⟨x.val, h1⟩; rw [hxy] at this; simp [C] at this
    · exfalso; have := heC ⟨y.val, h2⟩; rw [← hxy] at this; simp [C] at this
    · have := hf.1 hxy; simp at this; exact Fin.ext (by omega)
  let p : Perm (2*k+4) := Equiv.ofBijective pf (Finite.injective_iff_bijective.mp hpf)
  have hpv : ∀ i, p i = pf i := fun i => rfl
  refine ⟨p, ?_, ?_⟩
  · simp only [m117S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i => ?_, fun i j hij hj => ?_⟩
    · rw [hpv]
      by_cases hi : i.val < k+3
      · have := (pf i).isLt
        simp only [width]; rw [if_pos hi]; omega
      · simp only [pf]; rw [dif_neg hi]
        have h1 := hf.2 ⟨i.val - (k+3), by omega⟩
        simp only [width]; rw [if_neg hi]; simp only at h1; omega
    · rw [hpv, hpv]; simp only [pf]
      have hi : i.val < k+3 := by rw [Fin.lt_def] at hij; omega
      rw [dif_pos hi, dif_pos hj]
      exact e.strictMono (by rw [Fin.lt_def] at hij ⊢; simpa using hij)
  · funext t
    simp only [m117F, hpv, pf]
    rw [dif_neg (by omega)]
    congr 1; ext; simp only; omega

lemma m117_S_card (k : ℕ) : (m117S k).card = (k+3)^(k+1) := by
  rw [← m117_Tcard (2*k+4) (k+3) (k+1) (by omega)]
  exact Finset.card_bij (fun p _ => m117F k p) (fun p hp => m117_F_mem k p hp)
    (fun p hp q hq h => m117_F_inj k p q hp hq h) (fun f hf => by
      obtain ⟨p, hp, h⟩ := m117_F_surj k f hf; exact ⟨p, hp, h⟩)

lemma m117_rank {m : ℕ} (a b : Fin m → ℕ) (ha : Function.Injective a) (ham : ∀ i, a i < m)
    (hbm : ∀ i, b i < m) (hab : ∀ i j, a i < a j ↔ b i < b j) : a = b := by
  have hb : Function.Injective b := by
    intro i j h
    apply ha
    have h1 := hab i j; have h2 := hab j i
    rw [h] at h1 h2
    simp only [lt_irrefl, iff_false] at h1 h2
    omega
  let A : Fin m → Fin m := fun i => ⟨a i, ham i⟩
  let B : Fin m → Fin m := fun i => ⟨b i, hbm i⟩
  have hA : Function.Injective A := fun i j h => ha (by simpa [A] using congrArg Fin.val h)
  have hB : Function.Injective B := fun i j h => hb (by simpa [B] using congrArg Fin.val h)
  let eB := Equiv.ofBijective B (Finite.injective_iff_bijective.mp hB)
  let g : Fin m → Fin m := fun x => A (eB.symm x)
  have hg : StrictMono g := by
    intro x y hxy
    have hx : x = B (eB.symm x) := (eB.apply_symm_apply x).symm
    have hy : y = B (eB.symm y) := (eB.apply_symm_apply y).symm
    rw [hx, hy, Fin.lt_def] at hxy
    simp only [g, Fin.lt_def, A]
    exact (hab _ _).mpr hxy
  have hgs : Function.Surjective g := by
    have : Function.Injective g := hg.injective
    exact Finite.injective_iff_surjective.mp this
  have hgid : g = id := by
    rw [← hg.range_inj strictMono_id]
    rw [hgs.range_eq, Set.range_id]
  funext i
  have := congrFun hgid (B i)
  simp only [g, id] at this
  have h2 : eB.symm (B i) = i := eB.symm_apply_apply i
  rw [h2] at this
  exact congrArg Fin.val this

lemma m117_width_val (k : ℕ) (x : Fin (2*k+4)) (hx : k+3 ≤ x.val) :
    width k x = 2*k+4-(x.val-(k+3)+1) := by
  simp only [width]; rw [if_neg (by omega)]

lemma m117_312 (k : ℕ) (σ : Perm k) (p : Perm (2*k+4)) (hp : p ∈ m117S k) :
    ¬ BoardContains (combinedPattern ![3,1,2] σ) p := by
  simp only [m117S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rintro ⟨ρ, hρ, hord, -⟩
  have h01 : ρ ⟨0, by omega⟩ < ρ ⟨1, by omega⟩ := hρ (by rw [Fin.lt_def]; simp)
  have hord' := (hord ⟨1, by omega⟩ ⟨0, by omega⟩).mpr (by simp [combinedPattern])
  have h1 : k+3 ≤ (ρ ⟨1, by omega⟩).val := by
    by_contra hc
    have := hp.2 _ _ h01 (by omega)
    rw [Fin.lt_def] at this
    omega
  have := m117_gap ρ hρ (k+1) ⟨1, by omega⟩ ⟨k+2, by omega⟩ (by simp; omega)
  have := (ρ ⟨k+2, by omega⟩).isLt
  omega

def m117f0 (k : ℕ) (σ : Perm k) : Fin (k+1) → Fin (2*k+4) := fun t =>
  ⟨if h : t.val = 0 then 0 else 3 + (σ ⟨t.val-1, by omega⟩).val, by
    split_ifs
    · omega
    · have := (σ ⟨t.val-1, by omega⟩).isLt; omega⟩

lemma m117_f0_mem (k : ℕ) (σ : Perm k) : m117f0 k σ ∈ m117T (2*k+4) (k+3) (k+1) := by
  simp only [m117T, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun a b h => ?_, fun t => ?_⟩
  · simp only [m117f0, Fin.mk.injEq] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (by omega)
    · omega
    · omega
    · have := σ.injective (Fin.ext (by omega) : σ ⟨a.val-1, by omega⟩ = σ ⟨b.val-1, by omega⟩)
      simp only [Fin.mk.injEq] at this
      exact Fin.ext (by omega)
  · simp only [m117f0]
    split_ifs
    · omega
    · have := (σ ⟨t.val-1, by omega⟩).isLt; omega

lemma m117_P_bounds (k : ℕ) (σ : Perm k) (i : Fin (3+k)) :
    1 ≤ combinedPattern ![2,3,1] σ i ∧ combinedPattern ![2,3,1] σ i ≤ k+3 := by
  simp only [combinedPattern]
  split_ifs with h
  · obtain ⟨i, hi⟩ := i
    simp only at h
    interval_cases i <;> simp <;> omega
  · have := (σ ⟨i.val-3, by have hi := i.isLt; omega⟩).isLt; omega

lemma m117_231_unique (k : ℕ) (σ : Perm k) (p : Perm (2*k+4)) (hp : p ∈ m117S k)
    (hbc : BoardContains (combinedPattern ![2,3,1] σ) p) : m117F k p = m117f0 k σ := by
  simp only [m117S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨ρ, hρ, hord, hw⟩ := hbc
  set P := combinedPattern ![2,3,1] σ with hPdef
  have h12 : ρ ⟨1, by omega⟩ < ρ ⟨2, by omega⟩ := hρ (by rw [Fin.lt_def]; simp)
  have hord' := (hord ⟨2, by omega⟩ ⟨1, by omega⟩).mpr (by simp [hPdef, combinedPattern])
  have h2 : k+3 ≤ (ρ ⟨2, by omega⟩).val := by
    by_contra hc
    have := hp.2 _ _ h12 (by omega)
    rw [Fin.lt_def] at this
    omega
  have hlastρ := (ρ ⟨k+2, by omega⟩).isLt
  have hρi : ∀ i : Fin (3+k), 2 ≤ i.val → (ρ i).val = k+1+i.val := by
    intro i hi
    have g1 := m117_gap ρ hρ (i.val-2) ⟨2, by omega⟩ i (by simp; omega)
    have g2 := m117_gap ρ hρ (k+2-i.val) i ⟨k+2, by omega⟩ (by simp; omega)
    omega
  have hρk : (ρ ⟨k+2, by omega⟩).val = 2*k+3 := by
    have := hρi ⟨k+2, by omega⟩ (by simp); simp only at this; omega
  have hval : ∀ i, (p (ρ i)).val < 3+k := by
    intro i
    have := hw i ⟨k+2, by omega⟩
    rw [m117_width_val k _ (by omega), hρk] at this
    omega
  have hrank := m117_rank (fun i => (p (ρ i)).val) (fun i => P i - 1)
    (fun i j h => hρ.injective (p.injective (Fin.ext h))) hval
    (fun i => by have := m117_P_bounds k σ i; simp only [hPdef] at this ⊢; omega)
    (fun i j => by
      have := hord i j
      have hi := m117_P_bounds k σ i; have hj := m117_P_bounds k σ j
      rw [this]; simp only [hPdef] at hi hj ⊢; omega)
  funext t
  apply Fin.ext
  have hx : (⟨k+3+t.val, by omega⟩ : Fin (2*k+4)) = ρ ⟨t.val+2, by omega⟩ :=
    Fin.ext (by rw [hρi _ (by simp)]; simp; omega)
  simp only [m117F, m117f0]
  rw [hx]
  have := congrFun hrank ⟨t.val+2, by omega⟩
  rw [this]
  simp only [hPdef, combinedPattern]
  by_cases ht : t.val = 0
  · have e : (⟨t.val+2, by omega⟩ : Fin 3) = 2 := Fin.ext (by simp [ht])
    rw [dif_pos (by omega), dif_pos ht, e]; simp
  · rw [dif_neg (by omega), dif_neg ht]
    have e : (⟨t.val+2-3, by omega⟩ : Fin k) = ⟨t.val-1, by omega⟩ := Fin.ext (by simp)
    rw [e]; omega

lemma m117_231_exists (k : ℕ) (σ : Perm k) (p : Perm (2*k+4)) (hp : p ∈ m117S k)
    (hF : m117F k p = m117f0 k σ) : BoardContains (combinedPattern ![2,3,1] σ) p := by
  simp only [m117S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hlast : ∀ x : Fin (2*k+4), (hx : k+3 ≤ x.val) →
      (p x).val = if h : x.val = k+3 then 0 else 3 + (σ ⟨x.val-(k+4), by omega⟩).val := by
    intro x hx
    have := congrArg Fin.val (congrFun hF ⟨x.val - (k+3), by omega⟩)
    simp only [m117F, m117f0] at this
    have e : (⟨k+3+(x.val-(k+3)), by omega⟩ : Fin (2*k+4)) = x := Fin.ext (by simp; omega)
    rw [e] at this
    rw [this]
    by_cases h : x.val = k+3
    · rw [dif_pos (by omega), dif_pos h]
    · rw [dif_neg (by omega), dif_neg h]
      have e2 : (⟨x.val-(k+3)-1, by omega⟩ : Fin k) = ⟨x.val-(k+4), by omega⟩ := Fin.ext (by simp; omega)
      rw [e2]
  have hk3 : (p ⟨k+3, by omega⟩).val = 0 := by rw [hlast _ (by simp)]; simp
  have hlast3 : ∀ x : Fin (2*k+4), k+3 ≤ x.val → (p x).val = 0 ∨ 3 ≤ (p x).val := by
    intro x hx; rw [hlast x hx]; split_ifs <;> omega
  -- p 0 = 1
  have hp0 : (p ⟨0, by omega⟩).val = 1 := by
    set x := p.symm ⟨1, by omega⟩ with hxdef
    have hpx : p x = ⟨1, by omega⟩ := by simp [hxdef]
    have hx1 : x.val < k+3 := by
      by_contra hc
      have := hlast3 x (by omega); rw [hpx] at this; simp at this
    by_cases hx0 : x.val = 0
    · have : x = ⟨0, by omega⟩ := Fin.ext hx0
      rw [← this, hpx]
    · exfalso
      have := hp.2 ⟨0, by omega⟩ x (Fin.lt_def.mpr (show 0 < x.val by omega)) hx1
      rw [hpx, Fin.lt_def] at this
      have h0 : (p ⟨0, by omega⟩).val = (p ⟨k+3, by omega⟩).val := by
        change (p ⟨0, _⟩).val < 1 at this
        omega
      have := p.injective (Fin.ext h0)
      simp at this
  have hp1 : (p ⟨1, by omega⟩).val = 2 := by
    set x := p.symm ⟨2, by omega⟩ with hxdef
    have hpx : p x = ⟨2, by omega⟩ := by simp [hxdef]
    have hx1 : x.val < k+3 := by
      by_contra hc
      have := hlast3 x (by omega); rw [hpx] at this; simp at this
    have hx0 : x.val ≠ 0 := by
      intro h
      have : x = ⟨0, by omega⟩ := Fin.ext h
      rw [this] at hpx; rw [hpx] at hp0; simp at hp0
    by_cases hx01 : x.val = 1
    · have : x = ⟨1, by omega⟩ := Fin.ext hx01
      rw [← this, hpx]
    · exfalso
      have := hp.2 ⟨1, by omega⟩ x (Fin.lt_def.mpr (show 1 < x.val by omega)) hx1
      rw [hpx, Fin.lt_def] at this
      simp only at this
      have h01 := hp.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.lt_def.mpr (show 0 < 1 by omega))
        (show 1 < k+3 by omega)
      rw [Fin.lt_def] at h01
      omega
  let ρ : Fin (3+k) → Fin (2*k+4) := fun i =>
    ⟨if i.val < 2 then i.val else k+1+i.val, by split_ifs <;> omega⟩
  have hval : ∀ i, (p (ρ i)).val + 1 = combinedPattern ![2,3,1] σ i := by
    intro i
    obtain ⟨i, hi⟩ := i
    by_cases h0 : i = 0
    · subst h0
      have e : ρ ⟨0, hi⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [ρ])
      rw [e, hp0]; simp [combinedPattern]
    by_cases h1 : i = 1
    · subst h1
      have e : ρ ⟨1, hi⟩ = ⟨1, by omega⟩ := Fin.ext (by simp [ρ])
      rw [e, hp1]; simp [combinedPattern]
    by_cases h2 : i = 2
    · subst h2
      have e : ρ ⟨2, hi⟩ = ⟨k+3, by omega⟩ := Fin.ext (by simp [ρ])
      rw [e, hk3]; simp [combinedPattern]
    · have e : ρ ⟨i, hi⟩ = ⟨k+1+i, by omega⟩ := Fin.ext (by simp [ρ]; omega)
      rw [e, hlast _ (by simp only [Fin.val_mk]; omega)]
      rw [dif_neg (by simp only [Fin.val_mk]; omega)]
      simp only [combinedPattern, Fin.val_mk]
      rw [dif_neg (by omega)]
      have e : (⟨k+1+i-(k+4), by omega⟩ : Fin k) = ⟨i-3, by omega⟩ := Fin.ext (by simp; omega)
      rw [e]; omega
  refine ⟨ρ, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Fin.lt_def] at hij ⊢
    simp only [ρ]
    split_ifs <;> omega
  · intro i j
    rw [← hval i, ← hval j]; omega
  · intro i j
    rw [hval i]
    have := (m117_P_bounds k σ i).2
    have := m117_width_ge k (ρ j)
    omega

open Classical in
lemma m117_fiber_eq {k : ℕ} (σ : Perm k) (h : Fin 3 → ℕ) :
    fiberCount σ h = ((m117S k).filter (fun p => ¬ BoardContains (combinedPattern h σ) p)).card := by
  unfold fiberCount m117S
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro p _
  simp [and_assoc]

theorem solution (k : ℕ) (σ : Perm k) :
    fiberCount σ ![2,3,1] = (k+3)^(k+1)-1 ∧
      fiberCount σ ![3,1,2] = (k+3)^(k+1) := by
  classical
  constructor
  · rw [m117_fiber_eq, ← m117_S_card]
    obtain ⟨p0, hp0, hF0⟩ := m117_F_surj k (m117f0 k σ) (m117_f0_mem k σ)
    have hone : ((m117S k).filter (fun p => BoardContains (combinedPattern ![2,3,1] σ) p)) = {p0} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hbc⟩
        exact m117_F_inj k q p0 hq hp0 (by rw [m117_231_unique k σ q hq hbc, hF0])
      · rintro rfl
        exact ⟨hp0, m117_231_exists k σ q hp0 hF0⟩
    have := Finset.card_filter_add_card_filter_not
      (s := m117S k) (fun p => BoardContains (combinedPattern ![2,3,1] σ) p)
    rw [hone, Finset.card_singleton] at this
    omega
  · rw [m117_fiber_eq, ← m117_S_card]
    congr 1
    apply Finset.filter_true_of_mem
    intro p hp
    exact m117_312 k σ p hp
