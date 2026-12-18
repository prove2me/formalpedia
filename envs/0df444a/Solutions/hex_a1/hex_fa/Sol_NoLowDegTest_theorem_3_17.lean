-- Prove2me | solution 1 for NoLowDegTest.theorem_3_17
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:13:41.736449+00:00
-- url     : https://prove2.me/submissions/93955b59-757c-4b78-a67b-10362406acff
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_66.hex_1e.Def_NoLowDegTest_Haar
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
import Definitions.hex_52.hex_74.Def_TwoFoldOPI_Supplement_rmCount
import Theorems.hex_4d.hex_8c.Thm_NoLowDegTest_theorem_5_4
import Theorems.hex_e1.hex_b0.Thm_NoLowDegTest_lemma_5_12
import Theorems.hex_4d.hex_09.Thm_NoLowDegTest_corollary_3_8

set_option autoImplicit false

open Matrix ComplexOrder MeasureTheory

open NoLowDegTest

namespace T16

lemma errorProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (q t : ℕ) (y : ι → ZMod q) :
    0 ≤ errorProb q t y := by
  unfold errorProb; positivity

lemma map_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q] (t : ℕ)
    (V : Submodule (ZMod q) (ι → ZMod q)) (S : Finset (Fin t → ι))
    (huniq : ∀ a ∈ S, ∀ a' ∈ S, ((errVec a : ι → ZMod q) - errVec a') ∈ V →
      (errVec a : ι → ZMod q) = errVec a') :
    (S.card : ℝ) / (Fintype.card ι : ℝ) ^ t ≤ pDecode t V := by
  classical
  set Y : Finset (ι → ZMod q) := S.image (fun a => (errVec a : ι → ZMod q)) with hY
  have hVpos : (0 : ℝ) < (Nat.card V : ℝ) := by
    have : 0 < Nat.card V := Nat.card_pos
    exact_mod_cast this
  have h1 : ∀ x : ι → ZMod q, ∑ y ∈ Y.filter (fun y => y - x ∈ V), errorProb q t y ≤
      ⨆ v : V, errorProb q t (x + (v : ι → ZMod q)) := by
    intro x
    have hbdd : BddAbove (Set.range fun v : V => errorProb q t (x + (v : ι → ZMod q))) :=
      (Set.finite_range _).bddAbove
    have hcard : ∀ y1 ∈ Y.filter (fun y => y - x ∈ V), ∀ y2 ∈ Y.filter (fun y => y - x ∈ V),
        y1 = y2 := by
      intro y1 hy1 y2 hy2
      simp only [Finset.mem_filter, hY, Finset.mem_image] at hy1 hy2
      obtain ⟨⟨a1, ha1, rfl⟩, hv1⟩ := hy1
      obtain ⟨⟨a2, ha2, rfl⟩, hv2⟩ := hy2
      apply huniq a1 ha1 a2 ha2
      have := V.sub_mem hv1 hv2
      simpa using this
    by_cases hne : (Y.filter (fun y => y - x ∈ V)).Nonempty
    · obtain ⟨y, hy⟩ := hne
      have hs : Y.filter (fun y => y - x ∈ V) = {y} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨hy, fun z hz => hcard z hz y hy⟩
      rw [hs, Finset.sum_singleton]
      have hyx : y - x ∈ V := (Finset.mem_filter.1 hy).2
      calc errorProb q t y = errorProb q t (x + ((⟨y - x, hyx⟩ : V) : ι → ZMod q)) := by simp
        _ ≤ ⨆ v : V, errorProb q t (x + (v : ι → ZMod q)) := le_ciSup hbdd ⟨y - x, hyx⟩
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      exact le_ciSup_of_le hbdd 0 (errorProb_nonneg q t _)
  have hfib : ∀ y : ι → ZMod q, (Finset.univ.filter fun x : ι → ZMod q => y - x ∈ V).card =
      Nat.card V := by
    intro y
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    apply Fintype.card_congr
    exact { toFun := fun x => ⟨y - x.1, x.2⟩
            invFun := fun v => ⟨y - v.1, by simp⟩
            left_inv := fun x => by ext; simp
            right_inv := fun v => by ext; simp }
  have h2 : ∑ x : ι → ZMod q, ∑ y ∈ Y.filter (fun y => y - x ∈ V), errorProb q t y =
      (Nat.card V : ℝ) * ∑ y ∈ Y, errorProb q t y := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfib, mul_comm]
  have h3 : (S.card : ℝ) / (Fintype.card ι : ℝ) ^ t ≤ ∑ y ∈ Y, errorProb q t y := by
    unfold errorProb
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hfw := Finset.card_eq_sum_card_fiberwise (f := fun a : Fin t → ι => (errVec a : ι → ZMod q))
      (s := Finset.univ.filter fun a : Fin t → ι => (errVec a : ι → ZMod q) ∈ Y) (t := Y)
      (fun a ha => (Finset.mem_filter.1 ha).2)
    have hfw2 : ∀ y ∈ Y, ((Finset.univ.filter fun a : Fin t → ι => (errVec a : ι → ZMod q) ∈ Y).filter
        (fun a => (errVec a : ι → ZMod q) = y)).card =
        (Finset.univ.filter fun a : Fin t → ι => (errVec a : ι → ZMod q) = y).card := by
      intro y hy
      congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hy, h⟩
    rw [Finset.sum_congr rfl hfw2] at hfw
    have hS : S.card ≤ (Finset.univ.filter fun a : Fin t → ι => (errVec a : ι → ZMod q) ∈ Y).card := by
      apply Finset.card_le_card
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hY, Finset.mem_image]
      exact ⟨a, ha, rfl⟩
    rw [hfw] at hS
    exact_mod_cast hS
  unfold pDecode
  rw [← Finset.sum_div]
  rw [le_div_iff₀ hVpos]
  calc (S.card : ℝ) / (Fintype.card ι : ℝ) ^ t * (Nat.card V : ℝ)
      ≤ (∑ y ∈ Y, errorProb q t y) * (Nat.card V : ℝ) := by
        apply mul_le_mul_of_nonneg_right h3 hVpos.le
    _ = ∑ x : ι → ZMod q, ∑ y ∈ Y.filter (fun y => y - x ∈ V), errorProb q t y := by
        rw [h2, mul_comm]
    _ ≤ ∑ x : ι → ZMod q, ⨆ v : V, errorProb q t (x + (v : ι → ZMod q)) :=
        Finset.sum_le_sum (fun x _ => h1 x)

/-- The coordinate map of a functional on `P_{m,d,q}` in the monomial spanning family. -/
noncomputable def coordMap (m q : ℕ) (d : ℤ) :
    Module.Dual (ZMod q) (polySpace m q d) →ₗ[ZMod q] (Monos m q d → ZMod q) where
  toFun φ := fun α => φ ⟨monomial α.1, Submodule.subset_span ⟨α, rfl⟩⟩
  map_add' φ ψ := by funext α; simp
  map_smul' c φ := by funext α; simp

lemma coordMap_evalE (m q : ℕ) (d : ℤ) (u : Fin m → ZMod q) :
    coordMap m q d (evalE m q d u) = column m q d u := by
  funext α; rfl

lemma coordMap_ker (m q : ℕ) (d : ℤ) : LinearMap.ker (coordMap m q d) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro φ hφ
  ext ⟨f, hf⟩
  simp only [LinearMap.zero_apply]
  have hspan : ∀ g (hg : g ∈ polySpace m q d), φ ⟨g, hg⟩ = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, rfl⟩ := hx
      exact congrFun hφ α
    | zero => exact (map_zero φ : φ 0 = 0) ▸ rfl
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, Submodule.add_mem _ hx hy⟩ : polySpace m q d) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, ihx, ihy, add_zero]
    | smul c x hx ih =>
      have : (⟨c • x, Submodule.smul_mem _ c hx⟩ : polySpace m q d) = c • ⟨x, hx⟩ := rfl
      rw [this, map_smul, ih, smul_zero]
  exact hspan f hf


lemma errVec_apply {m q : ℕ} [hq : Fact q.Prime] {t : ℕ} (a : Fin t → (Fin m → ZMod q))
    (ha : Function.Injective a) (x : Fin m → ZMod q) :
    (errVec a : (Fin m → ZMod q) → ZMod q) x = if x ∈ Finset.univ.image a then 1 else 0 := by
  unfold errVec
  rw [Finset.sum_apply]
  simp only [Pi.single_apply]
  by_cases hx : x ∈ Finset.univ.image a
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    rw [if_pos hx]
    have : ∀ i, (a j = a i) ↔ (j = i) := fun i => ⟨fun h => ha h, fun h => h ▸ rfl⟩
    simp only [this]
    rw [Finset.sum_ite_eq]; simp
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro h; apply hx; rw [h]; exact Finset.mem_image_of_mem a (Finset.mem_univ i)

lemma wt_errVec {m q : ℕ} [hq : Fact q.Prime] {t : ℕ} (a : Fin t → (Fin m → ZMod q))
    (ha : Function.Injective a) : wt (errVec a : (Fin m → ZMod q) → ZMod q) = t := by
  unfold wt
  have : (Finset.univ.filter fun x => (errVec a : (Fin m → ZMod q) → ZMod q) x ≠ 0) =
      Finset.univ.image a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, errVec_apply a ha]
    by_cases hx : x ∈ Finset.univ.image a
    · simp only [hx, if_true, ne_eq, one_ne_zero, not_false_eq_true]
    · simp only [hx, if_false, ne_eq, not_true_eq_false]
  rw [this, Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]


lemma polySpace_mono (m q : ℕ) {d1 d2 : ℤ} (h : d1 ≤ d2) : polySpace m q d1 ≤ polySpace m q d2 := by
  apply Submodule.span_mono
  rintro f ⟨α, rfl⟩
  exact ⟨⟨α.1, le_trans α.2 h⟩, rfl⟩

lemma rmCount_sat {q : ℕ} [hq : Fact q.Prime] (r d : ℕ) (h : r * (q - 1) ≤ d) :
    TwoFoldOPI.Supplement.rmCount q r d = q ^ r := by
  unfold TwoFoldOPI.Supplement.rmCount
  rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  intro α _
  calc ∑ i, (α i : ℕ) ≤ ∑ _i : Fin r, (q - 1) := Finset.sum_le_sum (fun i _ => by
        have := (α i).2; omega)
    _ = r * (q - 1) := by simp
    _ ≤ d := h

lemma wt_errVec_le {m q : ℕ} [hq : Fact q.Prime] {t : ℕ} (a : Fin t → (Fin m → ZMod q)) :
    wt (errVec a : (Fin m → ZMod q) → ZMod q) ≤ t := by
  unfold wt
  calc _ ≤ (Finset.univ.image a).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        by_contra hn
        apply hx
        unfold errVec
        rw [Finset.sum_apply]
        apply Finset.sum_eq_zero
        intro i _
        rw [Pi.single_apply, if_neg]
        intro h; apply hn; rw [h]; exact Finset.mem_image_of_mem a (Finset.mem_univ i)
    _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
    _ = t := by simp

lemma uniqD {m q : ℕ} [hq : Fact q.Prime] (D d' t : ℕ) (hdd : 2 * d' + 1 ≤ D)
    (a a' : Fin t → (Fin m → ZMod q))
    (ha : LinearIndependent (ZMod q) (fun i => evalE m q d' (a i)))
    (hmem : (errVec a' : (Fin m → ZMod q) → ZMod q) - errVec a ∈ dualCode (RM q m (D : ℤ))) :
    (errVec a' : (Fin m → ZMod q) → ZMod q) = errVec a := by
  have hinj : Function.Injective a := fun i j hij => ha.injective (by simp only [hij])
  have h2 : LinearIndependent (ZMod q) (fun i => column m q d' (a i)) := by
    have := ha.map' (coordMap m q d') (coordMap_ker m q d')
    simpa [Function.comp_def, coordMap_evalE] using this
  have key := lemma_5_12 d' t ⟨a, hinj⟩ (fun _ => 1) h2 (errVec a') (wt_errVec_le a')
  have hE : (∑ i, Pi.single ((⟨a, hinj⟩ : Fin t ↪ (Fin m → ZMod q)) i)
      (((fun _ => (1 : (ZMod q)ˣ)) i : (ZMod q)ˣ) : ZMod q) : (Fin m → ZMod q) → ZMod q) =
      errVec a := by
    unfold errVec; simp
  rw [hE] at key
  apply key
  intro f hf
  have hf' : f ∈ RM q m (D : ℤ) := polySpace_mono m q (by push_cast; omega) hf
  have h0 := hmem f hf'
  simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h0
  rw [show (∑ x, errVec a' x * f x) = ∑ x, f x * errVec a' x from
    Finset.sum_congr rfl (fun x _ => mul_comm _ _), h0]
  exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)

/-- Decoding bound for the dual of `RM_q[m, D]` whenever `2d' + 1 ≤ D`. -/
lemma decode_bound {m q : ℕ} [hq : Fact q.Prime] (hm : 1 ≤ m) (D d' r t : ℕ) (hD : 2 * d' + 1 ≤ D)
    (hd' : d' ≤ m * (q - 1)) (hr : r ≤ m) (ht : t ≤ TwoFoldOPI.Supplement.rmCount q r d') :
    1 - (t : ℝ) * (q : ℝ) ^ ((r : ℤ) - m) ≤ pDecode t (dualCode (RM q m (D : ℤ))) := by
  classical
  have h54 := theorem_5_4 hm d' r t hd' hr ht
  refine le_trans h54 ?_
  have hmap := map_bound (q := q) t (dualCode (RM q m (D : ℤ)))
    (Finset.univ.filter fun v : Fin t → (Fin m → ZMod q) =>
      LinearIndependent (ZMod q) (fun i => evalE m q d' (v i)))
    (fun a ha a' ha' hmem => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
      have h1 : (errVec a' : (Fin m → ZMod q) → ZMod q) - errVec a ∈
          dualCode (RM q m (D : ℤ)) := by
        have := Submodule.neg_mem _ hmem
        simpa using this
      exact (uniqD D d' t hD a a' ha h1).symm)
  have hcard : (Fintype.card (Fin m → ZMod q) : ℝ) ^ t = (q : ℝ) ^ (m * t) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, ← pow_mul]
  rw [hcard] at hmap
  exact hmap

lemma choose_le_rmCount {q : ℕ} [hq : Fact q.Prime] (r k : ℕ) :
    r.choose k ≤ TwoFoldOPI.Supplement.rmCount q r k := by
  classical
  have h1 : 1 < q := hq.out.one_lt
  have hc : r.choose k = ((Finset.univ : Finset (Fin r)).powersetCard k).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hc]
  unfold TwoFoldOPI.Supplement.rmCount
  let f : Finset (Fin r) → (Fin r → Fin q) := fun S i => if i ∈ S then ⟨1, h1⟩ else ⟨0, by omega⟩
  apply Finset.card_le_card_of_injOn f
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have : ∑ i, ((f S i : Fin q) : ℕ) = S.card := by
      have e : ∀ i, ((f S i : Fin q) : ℕ) = if i ∈ S then 1 else 0 := by
        intro i; simp only [f]; split_ifs <;> rfl
      simp only [e]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
    omega
  · intro S hS S' hS' hSS'
    ext i
    have := congrFun hSS' i
    simp only [f] at this
    by_cases h : i ∈ S <;> by_cases h' : i ∈ S' <;> simp_all [Fin.ext_iff]

end T16

/-- Theorem 3.17, arXiv:2608.00265v1, p. 17: let `q` be prime, `C = RM_q[m,d]`, `d₀ = ⌊(d−1)/2⌋`,
`M = binom(⌊m/2⌋, d₀)` and `γ⋆ = √(M/q^{m/2})`. For every `γ ∈ (0,1)` the uniform ensemble of degree-`d`
phase states is a `γ`-approximate state `t`-design in trace distance for `t ≤ c·M` if `γ ≥ γ⋆` and
`t ≤ c·γ²q^{m/2}` if `γ < γ⋆`, where `c > 0` is a universal constant. -/
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [Fact q.Prime] (m d : ℕ), 1 ≤ d → ∀ γ : ℝ, 0 < γ → γ < 1 →
      ∀ t : ℕ,
        (if Real.sqrt ((((m / 2).choose ((d - 1) / 2) : ℕ) : ℝ) / (q : ℝ) ^ ((m : ℝ) / 2)) ≤ γ then
            (t : ℝ) ≤ c * (((m / 2).choose ((d - 1) / 2) : ℕ) : ℝ)
          else (t : ℝ) ≤ c * γ ^ 2 * (q : ℝ) ^ ((m : ℝ) / 2)) →
        traceNorm (rho (RM q m d) t - rhoHaar (Fin m → ZMod q) t) / 2 ≤ γ := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro q _ m d hd γ hγ0 hγ1 t hif
  set M : ℕ := (m / 2).choose ((d - 1) / 2) with hM
  set Q : ℝ := (q : ℝ) ^ ((m : ℝ) / 2) with hQ
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 : (0 : ℝ) < q := by linarith
  have hQpos : 0 < Q := Real.rpow_pos_of_pos hq0 _
  have hQ2 : Q ^ 2 = (q : ℝ) ^ m := by
    rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have hti : (t : ℝ) ≤ M ∧ (t : ℝ) ≤ 1 / 8 * γ ^ 2 * Q := by
    have hMQ : 0 ≤ (M : ℝ) / Q := div_nonneg (Nat.cast_nonneg M) hQpos.le
    have hsq := Real.sq_sqrt hMQ
    have hsn := Real.sqrt_nonneg ((M : ℝ) / Q)
    split_ifs at hif with h
    · have h1 : (M : ℝ) / Q ≤ γ ^ 2 := by nlinarith
      have h2 : (M : ℝ) ≤ γ ^ 2 * Q := by rwa [div_le_iff₀ hQpos] at h1
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) M]
    · push_neg at h
      have h1 : γ ^ 2 < (M : ℝ) / Q := by nlinarith
      have h2 : γ ^ 2 * Q < M := by rwa [lt_div_iff₀ hQpos] at h1
      constructor <;> nlinarith
  obtain ⟨htM, htQ⟩ := hti
  have h38 := corollary_3_8 (ι := Fin m → ZMod q) (RM q m d) t
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h38
  push_cast at h38
  refine le_trans h38 ?_
  rcases Nat.eq_zero_or_pos t with h0 | htpos
  · subst h0
    have hp : 1 ≤ pDecode 0 (dualCode (RM q m (d : ℤ))) := by
      have h := T16.map_bound (q := q) 0 (dualCode (RM q m (d : ℤ))) Finset.univ
        (fun a _ a' _ _ => by
          have : a = a' := Subsingleton.elim _ _
          rw [this])
      simpa using h
    have h2 : 1 - pDecode 0 (dualCode (RM q m (d : ℤ))) ^ 2 ≤ 0 := by nlinarith
    rw [Real.sqrt_eq_zero'.2 h2]
    simp; linarith
  · have hm : 1 ≤ m := by
      by_contra hm0
      have hm0' : m = 0 := by omega
      have hQ1 : Q = 1 := by rw [hQ, hm0']; simp
      rw [hQ1] at htQ
      have : (1 : ℝ) ≤ t := by exact_mod_cast htpos
      nlinarith
    set d' := min ((d - 1) / 2) (m * (q - 1)) with hd'
    have hD : 2 * d' + 1 ≤ d := by
      have := min_le_left ((d - 1) / 2) (m * (q - 1)); omega
    have hrm : m / 2 ≤ m := Nat.div_le_self _ _
    have ht' : t ≤ TwoFoldOPI.Supplement.rmCount q (m / 2) d' := by
      have h1 : t ≤ M := by exact_mod_cast htM
      have h2 := T16.choose_le_rmCount (q := q) (m / 2) ((d - 1) / 2)
      rcases le_total ((d - 1) / 2) (m * (q - 1)) with h | h
      · rw [hd', min_eq_left h]; omega
      · rw [hd', min_eq_right h, T16.rmCount_sat (m / 2) _ (Nat.mul_le_mul_right _ hrm)]
        rw [T16.rmCount_sat (m / 2) ((d - 1) / 2) (le_trans (Nat.mul_le_mul_right _ hrm) h)] at h2
        omega
    have hp := T16.decode_bound hm d d' (m / 2) t hD (min_le_right _ _) hrm ht'
    set p := pDecode t (dualCode (RM q m (d : ℤ))) with hpdef
    have hz : (q : ℝ) ^ (((m / 2 : ℕ) : ℤ) - m) * Q ≤ 1 := by
      rw [← Real.rpow_intCast, hQ, ← Real.rpow_add hq0]
      apply Real.rpow_le_one_of_one_le_of_nonpos hq1.le
      have : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := Nat.cast_div_le
      simp only [Int.cast_sub, Int.cast_natCast]
      linarith
    have hzpos : 0 ≤ (q : ℝ) ^ (((m / 2 : ℕ) : ℤ) - m) := by positivity
    have hsq : 1 - p ^ 2 ≤ γ ^ 2 / 4 := by
      have e1 : 1 - p ^ 2 ≤ 2 * (1 - p) := by nlinarith [sq_nonneg (1 - p)]
      have e2 : (t : ℝ) * (q : ℝ) ^ (((m / 2 : ℕ) : ℤ) - m) * Q ≤ t := by
        have := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) t); linarith
      have e3 : (t : ℝ) * (q : ℝ) ^ (((m / 2 : ℕ) : ℤ) - m) ≤ γ ^ 2 / 8 := by
        have e4 : (t : ℝ) * (q : ℝ) ^ (((m / 2 : ℕ) : ℤ) - m) * Q ≤ γ ^ 2 / 8 * Q := by nlinarith
        exact le_of_mul_le_mul_right e4 hQpos
      nlinarith
    have hsqrt : Real.sqrt (1 - p ^ 2) ≤ γ / 2 := by
      rw [show γ / 2 = Real.sqrt ((γ / 2) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
      apply Real.sqrt_le_sqrt; nlinarith
    have hsec : (t : ℝ) * ((t : ℝ) - 1) / (q : ℝ) ^ m ≤ γ / 64 := by
      rw [← hQ2, div_le_iff₀ (by positivity)]
      have h1 : (t : ℝ) * ((t : ℝ) - 1) ≤ (t : ℝ) ^ 2 := by nlinarith
      have h2 : (t : ℝ) ^ 2 ≤ (1 / 8 * γ ^ 2 * Q) ^ 2 := by
        apply pow_le_pow_left₀ (Nat.cast_nonneg _) htQ
      have h3 : (1 / 8 * γ ^ 2 * Q) ^ 2 ≤ γ / 64 * Q ^ 2 := by
        have : γ ^ 4 ≤ γ := by
          have h4 : γ ^ 4 = γ * γ ^ 3 := by ring
          rw [h4]
          have h5 : γ ^ 3 ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
          nlinarith
        nlinarith [sq_nonneg Q]
      linarith
    linarith
