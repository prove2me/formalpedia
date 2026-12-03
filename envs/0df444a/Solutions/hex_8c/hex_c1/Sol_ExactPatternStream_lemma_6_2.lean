-- Prove2me | solution 1 for ExactPatternStream.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:06:06.019517+00:00
-- url     : https://prove2.me/submissions/4359cd00-ab50-44ae-9280-61c9472513a9

import Mathlib
import Definitions.hex_b5.hex_ec.Def_ExactPatternStream_LinearMaps
import Theorems.hex_4b.hex_9a.Thm_ExactPatternStream_lemma_6_1

open ExactPatternStream
open scoped BigOperators

/- On valid windows, a total extension of the two input arrays removes the
   index proofs from the comparisons between different offsets. -/
private def window (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (m : ℕ) (P T : ℕ → V) (v : ℕ) : Submodule F V :=
  Submodule.span F {x | ∃ i < m, x = T (v+i) - P i}

private theorem window_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {m v : ℕ} {P T : ℕ → V} {D : Submodule F V} :
    window F m P T v ≤ D ↔ ∀ i < m, T (v+i) - P i ∈ D := by
  rw [window, Submodule.span_le]
  exact ⟨fun h i hi => h ⟨i, hi, rfl⟩, by rintro h _ ⟨i, hi, rfl⟩; exact h i hi⟩

private theorem map_window {F V V' : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V'] (f : V →ₗ[F] V') (m v : ℕ) (P T : ℕ → V) :
    (window F m P T v).map f = window F m (f ∘ P) (f ∘ T) v := by
  unfold window
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by simp⟩

private theorem delta_le_window {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {A R : ℕ → V} {m : ℕ} (hmatch : ∀ i < m, R i = A i) (v : ℕ) :
    deltaSpan F (fun i : Fin m => A i) v ≤ window F m A R v := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, hj, rfl⟩
  have hw := (window_le.mp (le_refl (window F m A R v))) j (by omega)
  simpa [Nat.add_comm v j, hmatch _ hj] using hw

private theorem prefix_period {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (A : ℕ → V) (m v : ℕ) (h : deltaSpan F (fun i : Fin m => A i) v = ⊥) :
    (List.ofFn fun i : Fin m => A i).HasPeriod v := by
  apply List.hasPeriod_iff_getElem?.mpr
  intro j hj
  simp only [List.length_ofFn] at hj
  have hv : j+v < m := by omega
  have hj' : j < m := by omega
  have hd : A (j+v) - A j ∈ deltaSpan F (fun i : Fin m => A i) v :=
    Submodule.subset_span ⟨j, hv, rfl⟩
  rw [h] at hd
  have he := (sub_eq_zero.mp hd).symm
  simp [hj', hv, he]

/- If the whole common prefix is periodic at both offsets, every mismatch
   for the smaller offset also occurs at the larger one. -/
private theorem period_windows_nested {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (A R : ℕ → V) (m u v : ℕ) (hmatch : ∀ i < m, R i = A i)
    (huv : u ≤ v) (hsmall : u+v ≤ m)
    (hu : deltaSpan F (fun i : Fin m => A i) u = ⊥)
    (hv : deltaSpan F (fun i : Fin m => A i) v = ⊥) :
    window F m A R u ≤ window F m A R v := by
  let w := List.ofFn fun i : Fin m => A i
  have hlen : w.length = m := List.length_ofFn
  have hpu := prefix_period A m u hu
  have hpv := prefix_period A m v hv
  have hg : w.HasPeriod (u.gcd v) := hpu.gcd hpv (by rw [hlen]; omega)
  apply window_le.mpr
  intro j hj
  by_cases h : u+j < m
  · have he := List.hasPeriod_iff_getElem?.mp hpu j (by simp; omega)
    have h' : j+u < m := by omega
    have he' : A j = A (j+u) := by simpa [List.getElem?_ofFn, hj, h'] using he
    rw [hmatch _ h, Nat.add_comm u j, he', sub_self]
    exact Submodule.zero_mem _
  · let k := u+j-v
    have hk : k < m := by dsimp [k]; omega
    have hidx : v+k = u+j := by dsimp [k]; omega
    let d := u.gcd v
    have hmod : k % d = j % d := calc
      _ = (v+k) % d := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right u v)]; simp
      _ = (u+j) % d := by rw [hidx]
      _ = j % d := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left u v)]; simp
    have e₁ := hg.getElem?_mod d k w (by omega)
    have e₂ := hg.getElem?_mod d j w (by omega)
    rw [hmod] at e₁
    have he : A j = A k := by simpa [w, List.getElem?_ofFn, hj, hk] using e₂.symm.trans e₁
    have hw := (window_le.mp (le_refl (window F m A R v))) k hk
    rwa [hidx, ← he] at hw

/- Under a surjection from dimension three to dimension two whose kernel is
   a line, the inverse image of every line is a plane. -/
private theorem lift_line {F : Type*} [Field F] (f : (Fin 3 → F) →ₗ[F] (Fin 2 → F))
    (hsur : Function.Surjective f) (hker : Module.finrank F (LinearMap.ker f) = 1)
    (S : Submodule F (Fin 2 → F)) (hdim : Module.finrank F S = 1) :
    Module.finrank F (S.comap f) = 2 := by
  have hbot : (⊥ : Submodule F (Fin 2 → F)) < S :=
    bot_lt_iff_ne_bot.mpr (Submodule.isAtom_iff_finrank_eq_one.mpr hdim).ne_bot
  have htop : S < ⊤ := lt_top_iff_ne_top.mpr (by
    intro he
    rw [he] at hdim
    simp at hdim)
  have hstrict {A B : Submodule F (Fin 2 → F)} (h : A < B) : A.comap f < B.comap f :=
    lt_of_le_of_ne (Submodule.comap_mono h.le) (fun e => h.ne ((Submodule.comap_injective_of_surjective hsur) e))
  have lo := Submodule.finrank_lt_finrank_of_lt (hstrict hbot)
  have hi := Submodule.finrank_lt_finrank_of_lt (hstrict htop)
  rw [Submodule.comap_bot, hker] at lo
  rw [Submodule.comap_top, finrank_top] at hi
  simp at hi
  omega

private def smallLines (F : Type*) [Field F] (m : ℕ) (X : Fin m → Fin 2 → F) :=
  {S : Submodule F (Fin 2 → F) | Module.finrank F S = 1 ∧
    ∃ v : ℕ, 1 ≤ v ∧ 3*v ≤ m ∧ deltaSpan F X v = S}

private theorem smallLines_finite {F : Type*} [Field F] (m : ℕ) (X : Fin m → Fin 2 → F) :
    (smallLines F m X).Finite := by
  classical
  apply ((Finset.range (m+1)).image (deltaSpan F X)).finite_toSet.subset
  rintro S ⟨_, v, _, hv, rfl⟩
  exact Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr (by omega), rfl⟩

private theorem short_cover {F : Type*} [Field F] (m w : ℕ) (hm : 1 ≤ m) (hw : 3*w ≤ m)
    (P T : ℕ → Fin 3 → F) (hanchor : Module.finrank F (window F m P T 0) = 1)
    (K : ℝ) (hK : 0 ≤ K)
    (hcount : ∀ X : Fin m → Fin 2 → F, ((smallLines F m X).ncard : ℝ) ≤ K * Real.logb 2 m) :
    ∃ C : Finset (Submodule F (Fin 3 → F)),
      (∀ W ∈ C, Module.finrank F W = 2) ∧
      (C.card : ℝ) ≤ (K+2) * Real.logb 2 (2*m) ∧
      ∀ v ≤ w, Module.finrank F (window F m P T v) = 1 → ∃ W ∈ C, window F m P T v ≤ W := by
  classical
  let D := window F m P T 0
  have hD : Module.finrank F D = 1 := hanchor
  have hdimq := D.finrank_quotient_add_finrank
  rw [hD] at hdimq
  simp at hdimq
  let e : ((Fin 3 → F) ⧸ D) ≃ₗ[F] (Fin 2 → F) := LinearEquiv.ofFinrankEq _ _ (by simp; omega)
  let f := e.toLinearMap.comp D.mkQ
  have hsur : Function.Surjective f := e.surjective.comp D.mkQ_surjective
  have hker : LinearMap.ker f = D := by ext x; simp [f]
  let A := f ∘ P
  let R := f ∘ T
  let X := fun i : Fin m => A i
  let E := fun v => window F m A R v
  let H := deltaSpan F X
  have hmap (v : ℕ) : (window F m P T v).map f = E v := map_window f m v P T
  have hmatch (i : ℕ) (hi : i < m) : R i = A i := by
    change f (T i) = f (P i)
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply LinearMap.mem_ker.mp
    rw [hker]
    simpa [D] using (window_le.mp (le_refl D)) i hi
  have hzero : E 0 = ⊥ := by
    apply le_antisymm _ bot_le
    apply window_le.mpr
    intro i hi
    simp [hmatch _ hi]
  let base : Submodule F (Fin 2 → F) := Submodule.span F {(![1,0] : Fin 2 → F)}
  have hbase : Module.finrank F base = 1 := finrank_span_singleton (by
    intro h
    simpa using congrFun h 0)
  let exceptional := (Finset.range (w+1)).filter fun v => H v = ⊥ ∧ Module.finrank F (E v) = 1
  let extra := if h : exceptional.Nonempty then E (exceptional.max' h) else base
  have hExtra : Module.finrank F extra = 1 := by
    by_cases h : exceptional.Nonempty
    · rw [show extra = E (exceptional.max' h) by simp [extra, h]]
      exact (Finset.mem_filter.mp (exceptional.max'_mem h)).2.2
    · rw [show extra = base by simp [extra, h]]
      exact hbase
  let small := (smallLines_finite m X).toFinset
  let L := insert base (insert extra small)
  let C := L.image (Submodule.comap f)
  have hLift (S : Submodule F (Fin 2 → F)) (hs : S ∈ L) : Module.finrank F S = 1 := by
    change S ∈ insert base (insert extra small) at hs
    simp only [Finset.mem_insert] at hs
    rcases hs with rfl | rfl | hs
    · exact hbase
    · exact hExtra
    · exact ((smallLines_finite m X).mem_toFinset.mp hs).1
  refine ⟨C, ?_, ?_, ?_⟩
  · intro W hW
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hW
    exact lift_line f hsur (hker ▸ hD) S (hLift S hS)
  · have hcard : C.card ≤ small.card + 2 := calc
      _ ≤ L.card := Finset.card_image_le
      _ ≤ _ := by have := Finset.card_insert_le base (insert extra small); have := Finset.card_insert_le extra small; dsimp [L]; omega
    have hS : (small.card : ℝ) ≤ K * Real.logb 2 m := by
      simpa only [small, ← Set.ncard_eq_toFinset_card] using hcount X
    have h2 : (1 : ℝ) ≤ Real.logb 2 (2*m) := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (show (0 : ℝ) < 2 by norm_num)
        (show (2:ℝ) ≤ 2*m by exact_mod_cast (show 2 ≤ 2*m by omega))
      simpa using this
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hm' (show (m:ℝ) ≤ 2*m by linarith)
    have hcard' : (C.card : ℝ) ≤ (small.card : ℝ) + 2 := by exact_mod_cast hcard
    nlinarith [mul_le_mul_of_nonneg_left hlog hK]
  · intro v hv hdim
    suffices ∃ S ∈ L, E v ≤ S by
      obtain ⟨S, hs, he⟩ := this
      exact ⟨S.comap f, Finset.mem_image.mpr ⟨S, hs, rfl⟩, Submodule.map_le_iff_le_comap.mp (hmap v ▸ he)⟩
    by_cases hbot : E v = ⊥
    · exact ⟨base, Finset.mem_insert_self .., hbot ▸ bot_le⟩
    have hEdim : Module.finrank F (E v) = 1 := by
      have h₁ := Submodule.one_le_finrank_iff.mpr hbot
      have h₂ := Submodule.finrank_map_le f (window F m P T v)
      rw [hmap, hdim] at h₂
      omega
    have hHE : H v ≤ E v := delta_le_window hmatch v
    by_cases heq : H v = E v
    · have hpos : 1 ≤ v := by
        by_contra! h
        have hev : v = 0 := by omega
        exact hbot (hev ▸ hzero)
      have hsmall : E v ∈ small := (smallLines_finite m X).mem_toFinset.mpr ⟨hEdim, v, hpos, by omega, heq⟩
      exact ⟨E v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hsmall), le_refl _⟩
    · have hH : H v = ⊥ := (Submodule.isAtom_iff_finrank_eq_one.mpr hEdim).2 _ (lt_of_le_of_ne hHE heq)
      have hmem : v ∈ exceptional := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hH, hEdim⟩
      have hne : exceptional.Nonempty := ⟨v,hmem⟩
      let r := exceptional.max' hne
      have hr := Finset.mem_filter.mp (exceptional.max'_mem hne)
      have hrv : v ≤ r := Finset.le_max' _ _ hmem
      have hrw : r < w+1 := Finset.mem_range.mp hr.1
      have hle := period_windows_nested A R m v r hmatch hrv (by omega) hH hr.2.1
      exact ⟨extra, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), by simpa [extra, hne, r] using hle⟩

/- Split the starts into blocks of floor(m/3)+1. In each nonempty block
   shift the text to its first one-dimensional mismatch space. -/
private theorem block_cover {F : Type*} [Field F] (m n : ℕ) (hm : 1 ≤ m)
    (P T : ℕ → Fin 3 → F) (K : ℝ) (hK : 0 ≤ K)
    (hcount : ∀ X : Fin m → Fin 2 → F, ((smallLines F m X).ncard : ℝ) ≤ K * Real.logb 2 m)
    (k : ℕ) :
    ∃ C : Finset (Submodule F (Fin 3 → F)),
      (∀ W ∈ C, Module.finrank F W = 2) ∧ (C.card : ℝ) ≤ (K+2) * Real.logb 2 (2*m) ∧
      ∀ v ≤ n-m, v / (m/3+1) = k → Module.finrank F (window F m P T v) = 1 →
        ∃ W ∈ C, window F m P T v ≤ W := by
  classical
  let s := m / 3 + 1
  let active := fun v => v ≤ n-m ∧ v / s = k ∧ Module.finrank F (window F m P T v) = 1
  by_cases h : ∃ v, active v
  · let u := Nat.find h
    obtain ⟨_, huk, hud⟩ := Nat.find_spec h
    have hshift (v : ℕ) : window F m P (fun i => T (u+i)) v = window F m P T (u+v) := by
      simp [window, Nat.add_assoc]
    have hu0 : Module.finrank F (window F m P (fun i => T (u+i)) 0) = 1 := by rw [hshift, Nat.add_zero]; exact hud
    obtain ⟨C, hdim, hcard, hcov⟩ := short_cover m (m/3) hm (by omega) P (fun i => T (u+i)) hu0 K hK hcount
    refine ⟨C, hdim, hcard, ?_⟩
    intro v hv hvk hdv
    have hvu : u ≤ v := Nat.find_min' h ⟨hv, hvk, hdv⟩
    have hclose : v-u ≤ m/3 := by
      have ha := Nat.mod_add_div v s
      have hb := Nat.mod_add_div u s
      have ht := Nat.mod_lt v (show 0 < s by dsimp [s]; omega)
      change u / s = k at huk
      change v / s = k at hvk
      rw [hvk] at ha
      rw [huk] at hb
      change v % s < m/3+1 at ht
      omega
    have he : u + (v-u) = v := by omega
    have hh := hcov (v-u) hclose (by rw [hshift, he]; exact hdv)
    rwa [hshift, he] at hh
  · have hm' : (1 : ℝ) ≤ 2*m := by exact_mod_cast (show 1 ≤ 2*m by omega)
    have hpos : 0 ≤ Real.logb 2 (2*m) := Real.logb_nonneg (by norm_num) hm'
    refine ⟨∅, by simp, by simp only [Finset.card_empty, Nat.cast_zero]; positivity, ?_⟩
    intro v hv hk hd
    exact False.elim (h ⟨v, hv, hk, hd⟩)

private def extendArray {V : Type*} [Zero V] {n : ℕ} (Y : Fin n → V) (j : ℕ) : V :=
  if h : j < n then Y ⟨j,h⟩ else 0

private theorem mismatch_eq_window {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {m n : ℕ} (P : Fin m → V) (T : Fin n → V) (v : ℕ) (hv : v+m ≤ n) :
    mismatchSpan F P T v = window F m (extendArray P) (extendArray T) v := by
  unfold mismatchSpan window
  congr 1
  ext x
  constructor
  · rintro ⟨i, hi, ht, rfl⟩
    exact ⟨i, hi, by simp [extendArray, hi, ht]⟩
  · rintro ⟨i, hi, rfl⟩
    have ht : v+i < n := by omega
    exact ⟨i, hi, ht, by simp [extendArray, hi, ht]⟩

/-- Lemma 6.2, using the two-dimensional difference-line bound (Lemma 6.1). -/
theorem solution : ∃ K : ℝ, ∀ (F : Type*) [Field F] (m n : ℕ) (P : Fin m → Fin 3 → F)
    (T : Fin n → Fin 3 → F), 1 ≤ m → m ≤ n →
    ∃ U : Finset (Submodule F (Fin 3 → F)),
      (∀ W ∈ U, Module.finrank F W = 2) ∧
      (U.card : ℝ) ≤ K * ((n : ℝ) / m) * Real.logb 2 (2 * m) ∧
      ∀ v : ℕ, v ≤ n - m → Module.finrank F (mismatchSpan F P T v) = 1 →
        ∃ W ∈ U, mismatchSpan F P T v ≤ W := by
  classical
  obtain ⟨K₀, hK₀⟩ := ExactPatternStream.lemma_6_1
  let K := max 0 K₀
  have hK : 0 ≤ K := le_max_left ..
  refine ⟨3*(K+2), ?_⟩
  intro F _ m n P T hm hmn
  have hlog : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
  have hcount (X : Fin m → Fin 2 → F) : ((smallLines F m X).ncard : ℝ) ≤ K * Real.logb 2 m :=
    (hK₀ F m X hm).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hlog)
  choose C hCdim hCcard hCov using block_cover m n hm (extendArray P) (extendArray T) K hK hcount
  let s := m/3+1
  let b := (n-m)/s+1
  let U := (Finset.range b).biUnion C
  refine ⟨U, ?_, ?_, ?_⟩
  · intro W hW
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hW
    exact hCdim k W hk
  · have hb : b*m ≤ 3*n := calc
      b*m = ((n-m)/s)*m +m := by dsimp [b]; ring
      _ ≤ ((n-m)/s)*(3*s) +m := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by dsimp [s]; omega)) _
      _ = 3*(s*((n-m)/s))+m := by ring
      _ ≤ 3*n := by have := Nat.mul_div_le (n-m) s; omega
    have hmp : (0 : ℝ) < m := by exact_mod_cast hm
    have hbr : (b : ℝ) ≤ 3*((n:ℝ)/m) := by
      rw [← mul_div_assoc, le_div_iff₀ hmp]
      exact_mod_cast hb
    have hlog' : 0 ≤ Real.logb 2 (2*m) := Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ 2*m by omega))
    have hc : (U.card : ℝ) ≤ ∑ k ∈ Finset.range b, ((C k).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := Finset.range b) (t := C))
    calc
      (U.card : ℝ) ≤ ∑ k ∈ Finset.range b, ((C k).card : ℝ) := hc
      _ ≤ ∑ _k ∈ Finset.range b, (K+2)*Real.logb 2 (2*m) := Finset.sum_le_sum fun k _ => hCcard k
      _ = b*((K+2)*Real.logb 2 (2*m)) := by simp
      _ ≤ (3*((n:ℝ)/m))*((K+2)*Real.logb 2 (2*m)) := mul_le_mul_of_nonneg_right hbr (by positivity)
      _ = _ := by ring
  · intro v hv hd
    have he := mismatch_eq_window (F := F) P T v (by omega)
    obtain ⟨W, hw, hle⟩ := hCov (v/s) v hv rfl (he ▸ hd)
    exact ⟨W, Finset.mem_biUnion.mpr ⟨v/s, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hv)), hw⟩, he ▸ hle⟩
