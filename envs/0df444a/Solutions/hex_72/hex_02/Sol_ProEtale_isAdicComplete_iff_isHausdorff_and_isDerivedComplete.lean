-- Prove2me | solution 1 for ProEtale.isAdicComplete_iff_isHausdorff_and_isDerivedComplete
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-27T08:02:03.878803+00:00
-- url     : https://prove2.me/submissions/f2fb4e66-bac6-4701-bfae-040a1eec5e31

import Mathlib
import Definitions.hex_6f.hex_4d.Def_ProEtale_DerivedComplete

universe u v

open Submodule

/-- An element of `(gᵢⁿ)ᵢ • M` is a combination `∑ᵢ gᵢⁿ • uᵢ`. -/
private lemma exists_sum_of_mem_span_pow_smul {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] {r : ℕ} (g : Fin r → R) (n : ℕ) {x : M}
    (hx : x ∈ Ideal.span (Set.range fun i ↦ g i ^ n) • (⊤ : Submodule R M)) :
    ∃ w : Fin r → M, x = ∑ i, g i ^ n • w i := by
  refine Submodule.smul_induction_on (p := fun x ↦ ∃ w : Fin r → M, x = ∑ i, g i ^ n • w i) hx
    ?_ ?_
  · intro a ha m _
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 ha
    refine ⟨fun i ↦ c i • m, ?_⟩
    rw [← hc, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, mul_comm]
  · rintro x y hx hy
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨w', rfl⟩ := hy
    exact ⟨w + w', by simp [smul_add, Finset.sum_add_distrib]⟩

/-- An `I`-adically complete module is derived `I`-complete. -/
private lemma isDerivedComplete_of_isAdicComplete {R : Type u} [CommRing R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] [h : IsAdicComplete I M] :
    ProEtale.IsDerivedComplete I M := by
  intro x hx
  have hpow (k : ℕ) (m : M) : x ^ k • m ∈ (I ^ k • ⊤ : Submodule R M) :=
    smul_mem_smul (Ideal.pow_mem_pow hx k) mem_top
  refine ⟨?_, ?_⟩
  · -- injectivity: a sequence with `mₙ = x mₙ₊₁` has `mₙ ∈ ⋂ Iᵏ M`
    refine (injective_iff_map_eq_zero _).2 fun m hm ↦ funext fun n ↦ ?_
    have hstep (j : ℕ) : m j = x • m (j + 1) := by
      simpa [sub_eq_zero] using congrFun hm j
    have hk (k : ℕ) : m n = x ^ k • m (n + k) := by
      induction k with
      | zero => simp
      | succ k ih => rw [ih, hstep, smul_smul, ← pow_succ, add_assoc]
    refine h.haus _ fun k ↦ ?_
    rw [SModEq.zero, hk k]
    exact hpow k _
  · -- surjectivity: `mₙ = ∑ₖ xᵏ yₙ₊ₖ`
    intro y
    let s : ℕ → ℕ → M := fun N n ↦ ∑ k ∈ Finset.range N, x ^ k • y (n + k)
    have hs_succ (N n : ℕ) : s (N + 1) n = y n + x • s N (n + 1) := by
      simp only [s, Finset.sum_range_succ', Finset.smul_sum, smul_smul, ← pow_succ']
      rw [add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show n + (k + 1) = n + 1 + k by omega]
    have hs_cauchy (n : ℕ) {N N' : ℕ} (hNN' : N ≤ N') :
        s N n ≡ s N' n [SMOD (I ^ N • ⊤ : Submodule R M)] := by
      rw [SModEq.sub_mem, ← neg_mem_iff, neg_sub]
      simp only [s]
      rw [← Finset.sum_range_add_sum_Ico _ hNN', add_sub_cancel_left]
      refine Submodule.sum_mem _ fun k hk ↦ ?_
      exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (Finset.mem_Ico.1 hk).1) (hpow k _)
    choose L hL using fun n ↦ h.prec (hs_cauchy n)
    refine ⟨L, funext fun n ↦ ?_⟩
    rw [ProEtale.towerDiff_apply, ← sub_eq_zero]
    refine h.haus _ fun N ↦ ?_
    rw [SModEq.zero]
    have h1 : s (N + 1) n - L n ∈ (I ^ N • ⊤ : Submodule R M) :=
      Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ N)) (SModEq.sub_mem.1 (hL n (N + 1)))
    have h2 : x • (s N (n + 1) - L (n + 1)) ∈ (I ^ N • ⊤ : Submodule R M) :=
      Submodule.smul_mem _ x (SModEq.sub_mem.1 (hL (n + 1) N))
    have : L n - x • L (n + 1) - y n = x • (s N (n + 1) - L (n + 1)) - (s (N + 1) n - L n) := by
      rw [hs_succ, smul_sub]
      abel
    rw [this]
    exact sub_mem h2 h1

/-- If `towerDiff g` is surjective for each generator `g` of `I`, then `M` is `I`-precomplete. -/
private lemma isPrecomplete_of_surjective {R : Type u} [CommRing R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] {r : ℕ} (g : Fin r → R)
    (hg : Ideal.span (Set.range g) = I)
    (hsurj : ∀ i, Function.Surjective (ProEtale.towerDiff (g i) M)) : IsPrecomplete I M := by
  -- `Jₙ = (g₁ⁿ, …, gᵣⁿ)` contains a power of `I`
  have hJ (n : ℕ) : ∃ k, I ^ k ≤ Ideal.span (Set.range fun i ↦ g i ^ n) := by
    refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (hg ▸ Submodule.fg_span (Set.finite_range g))
    rw [← hg, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨n, Ideal.subset_span ⟨i, rfl⟩⟩
  choose k hk using hJ
  -- a monotone choice `K n ≥ n` with `I ^ K n ≤ Jₙ`
  let K : ℕ → ℕ := fun n ↦ n + ∑ j ∈ Finset.range (n + 1), k j
  have hK_ge (n : ℕ) : n ≤ K n := Nat.le_add_right _ _
  have hK_mono (n : ℕ) : K n ≤ K (n + 1) := by
    exact Nat.add_le_add (Nat.le_succ n)
      (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ _)))
  have hK_J (n : ℕ) : I ^ K n ≤ Ideal.span (Set.range fun i ↦ g i ^ n) := by
    refine le_trans (Ideal.pow_le_pow_right (le_trans ?_ (Nat.le_add_left _ _))) (hk n)
    exact Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.self_mem_range_succ n)
  refine ⟨fun f hf ↦ ?_⟩
  -- the increments `f (K (n+1)) - f (K n) = ∑ᵢ gᵢⁿ uᵢ(n)`
  have hdec (n : ℕ) : ∃ w : Fin r → M, f (K (n + 1)) - f (K n) = ∑ i, g i ^ n • w i := by
    refine exists_sum_of_mem_span_pow_smul g n (Submodule.smul_mono_left (hK_J n) ?_)
    rw [← neg_mem_iff, neg_sub]
    exact SModEq.sub_mem.1 (hf (hK_mono n))
  choose w hw using hdec
  choose U hU using fun i ↦ hsurj i fun n ↦ w n i
  have hU' (i : Fin r) (n : ℕ) : U i n - g i • U i (n + 1) = w n i := by
    simpa using congrFun (hU i) n
  -- `cₙ = f (K n) + ∑ᵢ gᵢⁿ Uᵢ(n)` is constant
  have hc (n : ℕ) : f (K n) + ∑ i, g i ^ n • U i n = f (K 0) + ∑ i, U i 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, ← sub_eq_zero]
      have : f (K (n + 1)) = f (K n) + ∑ i, g i ^ n • w n i := by rw [← hw]; abel
      rw [this]
      simp only [← hU', smul_sub, smul_smul, ← pow_succ, Finset.sum_sub_distrib]
      abel
  refine ⟨f (K 0) + ∑ i, U i 0, fun n ↦ ?_⟩
  rw [← hc n, SModEq.sub_mem]
  have h1 : f n - f (K n) ∈ (I ^ n • ⊤ : Submodule R M) := SModEq.sub_mem.1 (hf (hK_ge n))
  have h2 : ∑ i, g i ^ n • U i n ∈ (I ^ n • ⊤ : Submodule R M) := by
    refine Submodule.sum_mem _ fun i _ ↦ smul_mem_smul (Ideal.pow_mem_pow ?_ n) mem_top
    exact hg ▸ Ideal.subset_span ⟨i, rfl⟩
  have : f n - (f (K n) + ∑ i, g i ^ n • U i n) = (f n - f (K n)) - ∑ i, g i ^ n • U i n := by
    abel
  rw [this]
  exact sub_mem h1 h2

theorem solution {R : Type u} [CommRing R] (I : Ideal R) (hI : I.FG) (M : Type v)
    [AddCommGroup M] [Module R M] :
    IsAdicComplete I M ↔ IsHausdorff I M ∧ ProEtale.IsDerivedComplete I M := by
  refine ⟨fun h ↦ ⟨h.toIsHausdorff, isDerivedComplete_of_isAdicComplete I M⟩, ?_⟩
  rintro ⟨hH, hD⟩
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hI
  have hP := isPrecomplete_of_surjective I M g hg fun i ↦
    (hD (g i) (hg ▸ Ideal.subset_span ⟨i, rfl⟩)).2
  exact { toIsHausdorff := hH, toIsPrecomplete := hP }
