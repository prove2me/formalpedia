-- Prove2me | solution 1 for EuclidDiamStream.lemma_3_9
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:06:05.853245+00:00
-- url     : https://prove2.me/submissions/55365cfe-a11a-4cae-8416-13ef9aab2302
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_ed.hex_44.Def_EuclidDiamStream_hardDist
import Definitions.hex_23.hex_45.Def_EuclidDiamStream_IsLinearSketch
import Definitions.hex_69.hex_10.Def_EuclidDiamStream_Solves
import Definitions.hex_8f.hex_5c.Def_EuclidDiamStream_spaceComplexity
import Theorems.hex_d2.hex_36.Thm_EuclidDiamStream_path_independent_reduction_scaled

section
namespace EuclidDiamStream.Dev.L39

open BoolCSPDel Matrix

/-! ### Streams -/

section Streams

variable {X : Type} [DecidableEq X] [Fintype X]

noncomputable def stream (b : Bool) (v : X → ℤ) : List (X × Bool) :=
  Finset.univ.toList.flatMap (fun x => List.replicate (v x).toNat (x, b))

lemma freq_append (a b : List (X × Bool)) (C : X) : freq (a ++ b) C = freq a C + freq b C := by
  simp [freq]

lemma freq_replicate (k : ℕ) (x C : X) (b : Bool) :
    freq (List.replicate k (x, b)) C = if x = C then (if b then (k : ℤ) else -(k : ℤ)) else 0 := by
  unfold freq
  rw [List.map_replicate, List.sum_replicate]
  by_cases h : x = C <;> cases b <;> simp [h]

lemma freq_flatMap (l : List X) (g : X → List (X × Bool)) (C : X) :
    freq (l.flatMap g) C = (l.map (fun x => freq (g x) C)).sum := by
  induction l with
  | nil => simp [freq]
  | cons a l ih => simp [List.flatMap_cons, freq_append, ih]

lemma freq_stream (b : Bool) (v : X → ℤ) (hv : ∀ x, 0 ≤ v x) (C : X) :
    freq (stream b v) C = if b then v C else -(v C) := by
  unfold stream
  rw [freq_flatMap, Finset.sum_map_toList]
  simp only [freq_replicate]
  rw [Finset.sum_ite_eq' Finset.univ C]
  simp [Int.toNat_of_nonneg (hv C)]

lemma mem_stream {b : Bool} {v : X → ℤ} {u : X × Bool} (h : u ∈ stream b v) : u.2 = b := by
  unfold stream at h
  rw [List.mem_flatMap] at h
  obtain ⟨x, _, hx⟩ := h
  rw [List.eq_of_mem_replicate hx]

lemma freq_nonneg_of_true (s : List (X × Bool)) (h : ∀ u ∈ s, u.2 = true) (C : X) :
    0 ≤ freq s C := by
  unfold freq
  apply List.sum_nonneg
  intro z hz
  rw [List.mem_map] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  rw [h u hu]
  split_ifs <;> simp_all

lemma freq_nonpos_of_false (s : List (X × Bool)) (h : ∀ u ∈ s, u.2 = false) (C : X) :
    freq s C ≤ 0 := by
  unfold freq
  induction s with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have := ih (fun u hu => h u (by simp [hu]))
    rw [List.map_cons, List.sum_cons]
    have : (if a.1 = C then (if a.2 then (1 : ℤ) else -1) else 0) ≤ 0 := by
      rw [ha]; split_ifs <;> simp_all
    omega

lemma prefix_append_cases {p σ a : List (X × Bool)} (h : p <+: σ ++ a) :
    p <+: σ ∨ ∃ q, q <+: a ∧ p = σ ++ q := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append σ a) with h1 | h1
  · exact Or.inl h1
  · obtain ⟨q, rfl⟩ := h1
    exact Or.inr ⟨q, (List.prefix_append_right_inj σ).1 h, rfl⟩

lemma legal_append_true {σ a : List (X × Bool)} (hσ : IsLegal σ) (ha : ∀ u ∈ a, u.2 = true) :
    IsLegal (σ ++ a) := by
  intro p hp C
  rcases prefix_append_cases hp with h | ⟨q, hq, rfl⟩
  · exact hσ p h C
  · rw [freq_append]
    have h1 := hσ σ (List.prefix_refl _) C
    have h2 := freq_nonneg_of_true q (fun u hu => ha u (hq.subset hu)) C
    omega

lemma legal_nil : IsLegal ([] : List (X × Bool)) := by
  intro p hp C
  rw [List.prefix_nil] at hp
  subst hp
  simp [freq]

lemma legal_stream_true (v : X → ℤ) : IsLegal (stream true v) := by
  have := legal_append_true (X := X) (a := stream true v) legal_nil (fun u hu => mem_stream hu)
  simpa using this

lemma legal_append_false {σ a : List (X × Bool)} (hσ : IsLegal σ) (ha : ∀ u ∈ a, u.2 = false)
    (h : ∀ C, 0 ≤ freq σ C + freq a C) : IsLegal (σ ++ a) := by
  intro p hp C
  rcases prefix_append_cases hp with h' | ⟨q, hq, rfl⟩
  · exact hσ p h' C
  · obtain ⟨t, rfl⟩ := hq
    have h1 := h C
    rw [freq_append] at h1
    rw [freq_append]
    have h2 := freq_nonpos_of_false t (fun u hu => ha u (by simp [hu])) C
    omega

end Streams

/-! ### Path independent algorithms -/

section Alg

variable {X Ω S O : Type} [DecidableEq X] [Fintype X]

noncomputable def f (B : TurnstileAlg X Ω S O) (ρ : Ω) (v : X → ℤ) : S :=
  B.run ρ (stream true v)

def PI (B : TurnstileAlg X Ω S O) : Prop :=
  ∀ (ρ : Ω) (σ τ : List (X × Bool)), IsLegal σ → IsLegal τ → freq σ = freq τ →
    B.run ρ σ = B.run ρ τ

lemma run_append_congr (B : TurnstileAlg X Ω S O) (ρ : Ω) {σ τ : List (X × Bool)}
    (h : B.run ρ σ = B.run ρ τ) (a : List (X × Bool)) : B.run ρ (σ ++ a) = B.run ρ (τ ++ a) := by
  unfold TurnstileAlg.run at *
  rw [List.foldl_append, List.foldl_append, h]

variable {B : TurnstileAlg X Ω S O}

lemma freq_stream_true (v : X → ℤ) (hv : ∀ x, 0 ≤ v x) : freq (stream true v) = v := by
  funext C
  rw [freq_stream true v hv]
  simp

lemma f_add (hB : PI B) (ρ : Ω) (v w : X → ℤ) (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x) :
    f B ρ (v + w) = B.run ρ (stream true v ++ stream true w) := by
  apply hB ρ
  · exact legal_stream_true _
  · exact legal_append_true (legal_stream_true _) (fun u hu => mem_stream hu)
  · funext C
    rw [freq_append, freq_stream_true v hv, freq_stream_true w hw,
      freq_stream_true (v + w) (fun x => add_nonneg (hv x) (hw x))]
    rfl

lemma f_sub (hB : PI B) (ρ : Ω) (v w : X → ℤ) (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x) :
    B.run ρ (stream true (v + w) ++ stream false w) = f B ρ v := by
  have hvw : ∀ x, 0 ≤ (v + w) x := fun x => add_nonneg (hv x) (hw x)
  have hfr : ∀ C, freq (stream true (v + w)) C + freq (stream false w) C = v C := by
    intro C
    rw [freq_stream_true _ hvw, freq_stream false w hw]
    simp
  apply hB ρ
  · apply legal_append_false (legal_stream_true _) (fun u hu => mem_stream hu)
    intro C
    rw [hfr]
    exact hv C
  · exact legal_stream_true _
  · funext C
    rw [freq_append, hfr, freq_stream_true v hv]

lemma f_cancel_add (hB : PI B) (ρ : Ω) (v v' w : X → ℤ) (hv : ∀ x, 0 ≤ v x)
    (hv' : ∀ x, 0 ≤ v' x) (hw : ∀ x, 0 ≤ w x) (h : f B ρ v = f B ρ v') :
    f B ρ (v + w) = f B ρ (v' + w) := by
  rw [f_add hB ρ v w hv hw, f_add hB ρ v' w hv' hw]
  exact run_append_congr B ρ h _

lemma f_cancel_sub (hB : PI B) (ρ : Ω) (v v' w : X → ℤ) (hv : ∀ x, 0 ≤ v x)
    (hv' : ∀ x, 0 ≤ v' x) (hw : ∀ x, 0 ≤ w x) (h : f B ρ (v + w) = f B ρ (v' + w)) :
    f B ρ v = f B ρ v' := by
  rw [← f_sub hB ρ v w hv hw, ← f_sub hB ρ v' w hv' hw]
  exact run_append_congr B ρ h _

def Hgrp (hB : PI B) (ρ : Ω) : AddSubgroup (X → ℤ) where
  carrier := {z | ∃ a b : X → ℤ, (∀ x, 0 ≤ a x) ∧ (∀ x, 0 ≤ b x) ∧ f B ρ a = f B ρ b ∧ z = a - b}
  zero_mem' := ⟨0, 0, fun _ => le_rfl, fun _ => le_rfl, rfl, by simp⟩
  neg_mem' := by
    rintro z ⟨a, b, ha, hb, h, rfl⟩
    exact ⟨b, a, hb, ha, h.symm, by simp⟩
  add_mem' := by
    rintro z z' ⟨a, b, ha, hb, h, rfl⟩ ⟨c, d, hc, hd, h', rfl⟩
    refine ⟨a + c, b + d, fun x => add_nonneg (ha x) (hc x), fun x => add_nonneg (hb x) (hd x),
      ?_, by abel⟩
    have h1 := f_cancel_add hB ρ a b c ha hb hc h
    have h2 := f_cancel_add hB ρ c d b hc hd hb h'
    rw [h1, add_comm b c, h2, add_comm d b]

lemma f_eq_of_mem (hB : PI B) (ρ : Ω) (v v' : X → ℤ) (hv : ∀ x, 0 ≤ v x)
    (hv' : ∀ x, 0 ≤ v' x) (h : v - v' ∈ Hgrp hB ρ) : f B ρ v = f B ρ v' := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := h
  have e : v + b = a + v' := by
    funext x
    have := congrFun he x
    simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
    omega
  apply f_cancel_sub hB ρ v v' b hv hv' hb
  rw [e, add_comm v' b]
  exact f_cancel_add hB ρ a b v' ha hb hv' hab

end Alg

/-! ### Linear algebra -/

lemma det_sq_le (t : ℕ) (m : ℝ) (E : Matrix (Fin t) (Fin t) ℝ) (hE : ∀ i j, |E i j| ≤ m) :
    E.det ^ 2 ≤ (m ^ 2 * t) ^ t := by
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    simp
  have hA : (Eᴴ * E).PosSemidef := posSemidef_conjTranspose_mul_self E
  have hdet : (Eᴴ * E).det = E.det ^ 2 := by
    rw [det_mul, det_conjTranspose]
    simp [sq]
  have htr : (Eᴴ * E).trace ≤ (t : ℝ) * (m ^ 2 * t) := by
    have : (Eᴴ * E).trace = ∑ i, ∑ j, (E j i) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, star_trivial, sq]
    rw [this]
    calc ∑ i, ∑ j, (E j i) ^ 2 ≤ ∑ _i : Fin t, ∑ _j : Fin t, m ^ 2 := by
          refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hE j i) 2
      _ = (t : ℝ) * (m ^ 2 * t) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  set lam := hA.isHermitian.eigenvalues with hlam
  have hnn : ∀ i, 0 ≤ lam i := fun i => hA.eigenvalues_nonneg i
  have hp : (Eᴴ * E).det = ∏ i, lam i := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    simp [hlam]
  have hs : (Eᴴ * E).trace = ∑ i, lam i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    simp [hlam]
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have amgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin t => (t : ℝ)⁻¹) lam
    (fun _ _ => by positivity) (by simp [htR.ne']) (fun i _ => hnn i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hnn i), ← Finset.mul_sum, ← hp, ← hs] at amgm
  have h2 : (Eᴴ * E).det ^ ((t : ℝ)⁻¹) ≤ m ^ 2 * t := by
    refine amgm.trans ?_
    rw [inv_mul_le_iff₀ htR]
    exact htr
  have h0 : 0 ≤ (Eᴴ * E).det := by rw [hdet]; positivity
  have h3 := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h2 t
  rw [Real.rpow_inv_natCast_pow h0 ht.ne'] at h3
  rwa [hdet] at h3

lemma int_det_le (t N m : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N) (htN : t ≤ N)
    (E : Matrix (Fin t) (Fin t) ℤ) (hE : ∀ i j, |E i j| ≤ (m : ℤ)) :
    |(E.det : ℝ)| ≤ ((m : ℝ) ^ 2 * N) ^ ((N : ℝ) / 2) := by
  have h1 := det_sq_le t m (E.map (Int.castRingHom ℝ)) (fun i j => by
    simp only [map_apply, eq_intCast]
    exact_mod_cast hE i j)
  have hd : (E.map (Int.castRingHom ℝ)).det = (E.det : ℝ) := by
    have := (Int.castRingHom ℝ).map_det E
    simpa [RingHom.mapMatrix_apply] using this.symm
  rw [hd] at h1
  have hbase : (1 : ℝ) ≤ (m : ℝ) ^ 2 * N := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h2 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [one_le_pow₀ (n := 2) h1]
  have h2 : (E.det : ℝ) ^ 2 ≤ ((m : ℝ) ^ 2 * N) ^ N := by
    refine h1.trans ?_
    refine (pow_le_pow_left₀ (by positivity) ?_ t).trans (pow_le_pow_right₀ hbase htN)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast htN) (by positivity)
  have h3 : (((m : ℝ) ^ 2 * N) ^ ((N : ℝ) / 2)) ^ 2 = ((m : ℝ) ^ 2 * N) ^ N := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ N]
    congr 1
    push_cast
    ring
  rw [← h3] at h2
  exact abs_le_of_sq_le_sq h2 (Real.rpow_nonneg (by positivity) _)

/-- A maximal independent subfamily of a finite set of integer vectors, with a nonsingular minor. -/
lemma exists_minor {X : Type} [Fintype X] [DecidableEq X] (G : Set (X → ℤ)) :
    ∃ (t : ℕ) (g : Fin t → X → ℤ) (I : Fin t → X), (∀ l, g l ∈ G) ∧ Function.Injective I ∧
      (Matrix.of (fun i l => g l (I i))).det ≠ 0 ∧
      ∀ u ∈ G, ∃ α : Fin t → ℚ, ∀ x, (u x : ℚ) = ∑ l, α l * (g l x : ℚ) := by
  classical
  let cast : (X → ℤ) → (X → ℚ) := fun u x => (u x : ℚ)
  obtain ⟨b, hbG, hbspan, hbli⟩ := exists_linearIndependent ℚ (cast '' G)
  have hbfin : b.Finite := hbli.setFinite
  have : Fintype b := hbfin.fintype
  let t := Fintype.card b
  let e : Fin t ≃ b := (Fintype.equivFin b).symm
  have hg : ∀ l : Fin t, ∃ u ∈ G, cast u = (e l : X → ℚ) := fun l => hbG (e l).2
  choose g hgG hgc using hg
  have hcol : LinearIndependent ℚ (fun l => cast (g l)) := by
    have : (fun l => cast (g l)) = (Subtype.val : b → X → ℚ) ∘ e := funext hgc
    rw [this]
    exact hbli.comp _ e.injective
  let A : Matrix X (Fin t) ℚ := Matrix.of (fun x l => (g l x : ℚ))
  have hrank : A.rank = t := by
    have h' : LinearIndependent ℚ Aᵀ.row := hcol
    have := h'.rank_matrix
    rw [rank_transpose] at this
    simpa using this
  have hrows : Submodule.span ℚ (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_row, hrank]
    simp
  obtain ⟨c, hcr, hcspan, hcli⟩ := exists_linearIndependent ℚ (Set.range A.row)
  have : Fintype c := hcli.setFinite.fintype
  have hbasis : Module.Basis c ℚ (Fin t → ℚ) :=
    Module.Basis.mk hcli (by rw [Subtype.range_coe, hcspan, hrows])
  have hcard : Fintype.card c = t := by
    have := Module.finrank_eq_card_basis hbasis
    simpa using this.symm
  let e' : Fin t ≃ c := (Fintype.equivFinOfCardEq hcard).symm
  have hI : ∀ i : Fin t, ∃ x, A.row x = (e' i : Fin t → ℚ) := fun i => hcr (e' i).2
  choose I hI using hI
  have hIinj : Function.Injective I := by
    intro i j h
    apply e'.injective
    apply Subtype.ext
    rw [← hI i, ← hI j, h]
  refine ⟨t, g, I, hgG, hIinj, ?_, ?_⟩
  · intro h0
    let M : Matrix (Fin t) (Fin t) ℤ := Matrix.of (fun i l => g l (I i))
    have hMli : LinearIndependent ℚ (M.map (Int.castRingHom ℚ)).row := by
      have : (M.map (Int.castRingHom ℚ)).row = (Subtype.val : c → Fin t → ℚ) ∘ e' := by
        funext i
        rw [Function.comp_apply, ← hI i]
        rfl
      rw [this]
      exact hcli.comp _ e'.injective
    rw [linearIndependent_rows_iff_isUnit, isUnit_iff_isUnit_det] at hMli
    have : (M.map (Int.castRingHom ℚ)).det = (M.det : ℚ) := by
      have := (Int.castRingHom ℚ).map_det M
      simpa [RingHom.mapMatrix_apply] using this.symm
    rw [this] at hMli
    have h0' : M.det = 0 := h0
    rw [h0'] at hMli
    simp at hMli
  · intro u hu
    have hmem : cast u ∈ Submodule.span ℚ (Set.range (fun l => cast (g l))) := by
      have : Set.range (fun l => cast (g l)) = b := by
        have h1 : (fun l => cast (g l)) = (Subtype.val : b → X → ℚ) ∘ e := funext hgc
        rw [h1, Set.range_comp, e.surjective.range_eq, Set.image_univ, Subtype.range_coe]
      rw [this, hbspan]
      exact Submodule.subset_span ⟨u, hu, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨α, hα⟩ := hmem
    refine ⟨α, fun x => ?_⟩
    have := congrFun hα x
    simpa [cast] using this.symm

/-! ### The sketch for one seed -/

lemma seed_sketch {X Ω S O : Type} [DecidableEq X] [Fintype X] [Nonempty X]
    (B : TurnstileAlg X Ω S O) (hB : PI B) (ρ : Ω) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (s : ℕ) (T : Matrix (Fin s) X ℤ) (k : ℕ), 0 < k ∧
      (∀ i x, |(T i x : ℝ)| ≤ ((m : ℝ) ^ 2 * (Fintype.card X : ℝ)) ^ ((Fintype.card X : ℝ) / 2)) ∧
      (∀ v v' : X → ℤ, T *ᵥ v = T *ᵥ v' → (k : ℤ) • (v - v') ∈ Hgrp hB ρ) ∧
      (∀ W : Set S, W.Finite →
        (∀ u : X → ℤ, (∀ x, 0 ≤ u x) → (∀ x, u x ≤ m) → f B ρ u ∈ W) →
        (m + 1) ^ s ≤ W.ncard) := by
  classical
  let G : Set (X → ℤ) := {z | ∃ u u' : X → ℤ, (∀ x, 0 ≤ u x) ∧ (∀ x, u x ≤ m) ∧
    (∀ x, 0 ≤ u' x) ∧ (∀ x, u' x ≤ m) ∧ f B ρ u = f B ρ u' ∧ z = u - u'}
  have hGb : ∀ z ∈ G, ∀ x, |z x| ≤ (m : ℤ) := by
    rintro z ⟨u, u', h1, h2, h3, h4, _, rfl⟩ x
    rw [Pi.sub_apply, abs_le]
    have := h1 x; have := h2 x; have := h3 x; have := h4 x
    omega
  have hGH : ∀ z ∈ G, z ∈ Hgrp hB ρ := by
    rintro z ⟨u, u', h1, _, h3, _, h, rfl⟩
    exact ⟨u, u', h1, h3, h, rfl⟩
  obtain ⟨t, g, I, hgG, hIinj, hdet, hspan⟩ := exists_minor G
  let M : Matrix (Fin t) (Fin t) ℤ := Matrix.of (fun i l => g l (I i))
  have hdet' : M.det ≠ 0 := hdet
  let J := {x : X // x ∉ Set.range I}
  let s := Fintype.card J
  let e : Fin s ≃ J := (Fintype.equivFin J).symm
  let cc : X → Fin t → ℤ := fun j => -(adjugate Mᵀ *ᵥ (fun l => g l j))
  let y : X → X → ℤ := fun j x =>
    (if x = j then M.det else 0) + ∑ i, (if x = I i then cc j i else 0)
  let T : Matrix (Fin s) X ℤ := Matrix.of (fun a x => y (e a).1 x)
  have hjI : ∀ (j : J) (i : Fin t), I i ≠ j.1 := fun j i h => j.2 ⟨i, h⟩
  have hsum : ∀ (j : X) (z : X → ℤ),
      ∑ x, y j x * z x = M.det * z j + ∑ i, cc j i * z (I i) := by
    intro j z
    simp only [y, add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul]
    congr 1
    · simp
    · rw [Finset.sum_comm]
      simp
  have hyg : ∀ (j : X) (l : Fin t), ∑ x, y j x * g l x = 0 := by
    intro j l
    rw [hsum]
    have h1 : Mᵀ *ᵥ cc j = -(M.det • fun l => g l j) := by
      simp only [cc, mulVec_neg, mulVec_mulVec, mul_adjugate, det_transpose, smul_mulVec,
        one_mulVec]
    have h2 := congrFun h1 l
    have h3 : (Mᵀ *ᵥ cc j) l = ∑ i, cc j i * g l (I i) := by
      simp only [mulVec, dotProduct, transpose_apply]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [h3] at h2
    rw [h2]
    simp
  have htN : t ≤ Fintype.card X := by
    simpa using Fintype.card_le_of_injective I hIinj
  have hN : 1 ≤ Fintype.card X := Fintype.card_pos
  have hMb : ∀ i l, |M i l| ≤ (m : ℤ) := fun i l => hGb _ (hgG l) _
  refine ⟨s, T, M.det.natAbs, Int.natAbs_pos.2 hdet', ?_, ?_, ?_⟩
  · intro a x
    let j := e a
    have hdetb : |(M.det : ℝ)| ≤
        ((m : ℝ) ^ 2 * (Fintype.card X : ℝ)) ^ ((Fintype.card X : ℝ) / 2) :=
      int_det_le t _ m hm hN htN M hMb
    have hccb : ∀ i, |(cc j.1 i : ℝ)| ≤
        ((m : ℝ) ^ 2 * (Fintype.card X : ℝ)) ^ ((Fintype.card X : ℝ) / 2) := by
      intro i
      have : cc j.1 i = -(Mᵀ.updateCol i (fun l => g l j.1)).det := by
        rw [← cramer_apply, cramer_eq_adjugate_mulVec]
        rfl
      rw [this, Int.cast_neg, abs_neg]
      apply int_det_le t _ m hm hN htN
      intro p q
      rw [updateCol_apply]
      split_ifs
      · exact hGb _ (hgG p) _
      · exact hMb q p
    show |((y j.1 x : ℤ) : ℝ)| ≤ _
    by_cases hx : x ∈ Set.range I
    · obtain ⟨i, rfl⟩ := hx
      have : y j.1 (I i) = cc j.1 i := by
        simp only [y, if_neg (hjI j i), zero_add, hIinj.eq_iff]
        simp
      rw [this]
      exact hccb i
    · have h0 : ∑ i, (if x = I i then cc j.1 i else 0) = 0 :=
        Finset.sum_eq_zero (fun i _ => if_neg (fun h => hx ⟨i, h.symm⟩))
      have : y j.1 x = if x = j.1 then M.det else 0 := by
        simp only [y, h0, add_zero]
      rw [this]
      split_ifs
      · exact hdetb
      · simp only [Int.cast_zero, abs_zero]
        exact Real.rpow_nonneg (by positivity) _
  · intro v v' hTv
    set z := v - v' with hz
    have hTz : T *ᵥ z = 0 := by rw [hz, mulVec_sub, hTv, sub_self]
    let β : Fin t → ℤ := adjugate M *ᵥ (fun i => z (I i))
    have hβ : M *ᵥ β = M.det • (fun i => z (I i)) := by
      simp only [β, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
    let z' : X → ℤ := fun x => M.det * z x - ∑ l, β l * g l x
    have hz'I : ∀ i, z' (I i) = 0 := by
      intro i
      have h := congrFun hβ i
      have h' : (M *ᵥ β) i = ∑ l, β l * g l (I i) := by
        simp only [mulVec, dotProduct]
        exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
      rw [h'] at h
      simp only [z', h, Pi.smul_apply, smul_eq_mul, sub_self]
    have hz'0 : ∀ x, z' x = 0 := by
      intro x
      by_cases hx : x ∈ Set.range I
      · obtain ⟨i, rfl⟩ := hx
        exact hz'I i
      · let j : J := ⟨x, hx⟩
        have h1 : ∑ w, y x w * z w = 0 := by
          have := congrFun hTz (e.symm j)
          simp only [mulVec, dotProduct, T, of_apply, Equiv.apply_symm_apply] at this
          exact this
        have h2 : ∑ w, y x w * z' w = 0 := by
          have : ∑ w, y x w * z' w
              = M.det * (∑ w, y x w * z w) - ∑ l, β l * (∑ w, y x w * g l w) := by
            simp only [z', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl (fun w _ => by ring)
            · rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun w _ => by ring))
          rw [this, h1]
          simp [hyg]
        rw [hsum] at h2
        simp only [hz'I, mul_zero, Finset.sum_const_zero, add_zero] at h2
        exact (mul_eq_zero.1 h2).resolve_left hdet'
    have heq : M.det • z = ∑ l, β l • g l := by
      funext x
      have := hz'0 x
      simp only [z', sub_eq_zero] at this
      simpa [Finset.sum_apply] using this
    have hmem : M.det • z ∈ Hgrp hB ρ := by
      rw [heq]
      exact sum_mem (fun l _ => zsmul_mem (hGH _ (hgG l)) _)
    rcases Int.natAbs_eq M.det with h | h
    · rwa [← h]
    · have : (M.det.natAbs : ℤ) = -M.det := by omega
      rw [this, neg_smul]
      exact neg_mem hmem
  · intro W hW hWmem
    let ext : (J → Fin (m + 1)) → X → ℤ := fun w x =>
      if h : x ∉ Set.range I then ((w ⟨x, h⟩ : ℕ) : ℤ) else 0
    have h0 : ∀ w x, 0 ≤ ext w x := by
      intro w x
      simp only [ext]
      split_ifs <;> positivity
    have h1 : ∀ w x, ext w x ≤ m := by
      intro w x
      simp only [ext]
      split_ifs with h
      · positivity
      · have := (w ⟨x, h⟩).isLt
        omega
    have hinj : Function.Injective (fun w => f B ρ (ext w)) := by
      intro w w' h
      have hG : ext w - ext w' ∈ G := ⟨ext w, ext w', h0 w, h1 w, h0 w', h1 w', h, rfl⟩
      obtain ⟨α, hα⟩ := hspan _ hG
      have hMα : (M.map (Int.castRingHom ℚ)) *ᵥ α = 0 := by
        funext i
        have := hα (I i)
        have hz : (ext w - ext w') (I i) = 0 := by
          have : ¬ (I i ∉ Set.range I) := not_not.2 ⟨i, rfl⟩
          simp only [Pi.sub_apply, ext, dif_neg this, sub_self]
        rw [hz, Int.cast_zero] at this
        rw [Pi.zero_apply, this]
        simp only [mulVec, dotProduct, map_apply, M, of_apply, eq_intCast]
        exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
      have hdQ : (M.map (Int.castRingHom ℚ)).det ≠ 0 := by
        have : (M.map (Int.castRingHom ℚ)).det = (M.det : ℚ) := by
          have := (Int.castRingHom ℚ).map_det M
          simpa [RingHom.mapMatrix_apply] using this.symm
        rw [this]
        exact_mod_cast hdet'
      have hα0 : α = 0 := eq_zero_of_mulVec_eq_zero hdQ hMα
      funext j
      have := hα j.1
      rw [hα0] at this
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Int.cast_eq_zero,
        Pi.sub_apply, sub_eq_zero, ext, dif_pos j.2, Nat.cast_inj] at this
      exact Fin.ext this
    have hsub : Set.range (fun w => f B ρ (ext w)) ⊆ W := by
      rintro _ ⟨w, rfl⟩
      exact hWmem _ (h0 w) (h1 w)
    have := Set.ncard_le_ncard hsub hW
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at this
    exact this

/-! ### Probability -/

lemma exists_good_seed {R V : Type} [Fintype R] (μ : PMF R) (D : PMF V) (bad : R → V → Prop)
    (C : ENNReal) (h : ∑' v, D v * μ.toOuterMeasure {ρ | bad ρ v} ≤ C) :
    ∃ ρ ∈ μ.support, D.toOuterMeasure {v | bad ρ v} ≤ C := by
  classical
  have hswap : ∑' v, D v * μ.toOuterMeasure {ρ | bad ρ v}
      = ∑ ρ, μ ρ * D.toOuterMeasure {v | bad ρ v} := by
    have h1 : ∀ v, D v * μ.toOuterMeasure {ρ | bad ρ v}
        = ∑ ρ, μ ρ * Set.indicator {v | bad ρ v} D v := by
      intro v
      rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      by_cases hb : bad ρ v
      · simp [Set.indicator, hb, mul_comm]
      · simp [Set.indicator, hb]
    simp_rw [h1]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
  rw [hswap] at h
  have hfinS : μ.support.Finite := Set.toFinite _
  set S : Finset R := hfinS.toFinset with hS
  have hmemS : ∀ ρ, ρ ∈ S ↔ ρ ∈ μ.support := fun ρ => hfinS.mem_toFinset
  have hne : S.Nonempty := by
    obtain ⟨ρ, hρ⟩ := μ.support_nonempty
    exact ⟨ρ, (hmemS ρ).2 hρ⟩
  obtain ⟨ρ0, hρ0, hmin⟩ := S.exists_min_image (fun ρ => D.toOuterMeasure {v | bad ρ v}) hne
  refine ⟨ρ0, (hmemS ρ0).1 hρ0, le_trans ?_ h⟩
  have h1 : ∑ ρ, μ ρ = 1 := (tsum_fintype (fun ρ => μ ρ)).symm.trans μ.tsum_coe
  calc D.toOuterMeasure {v | bad ρ0 v}
      = ∑ ρ, μ ρ * D.toOuterMeasure {v | bad ρ0 v} := by
        rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ ∑ ρ, μ ρ * D.toOuterMeasure {v | bad ρ v} := by
        refine Finset.sum_le_sum (fun ρ _ => ?_)
        by_cases hρ : ρ ∈ μ.support
        · exact mul_le_mul_right (hmin ρ ((hmemS ρ).2 hρ)) _
        · rw [(μ.apply_eq_zero_iff ρ).2 hρ]
          simp

lemma hardDist_support_nonneg (n : ℕ) (c : ℝ) (Δ : ℕ) (P U : ℕ+)
    (v : Point (hardDim n c) Δ → ℤ) (hv : v ∈ (hardDist n c Δ P U).support) :
    ∀ x, 0 ≤ v x := by
  unfold hardDist at hv
  rw [PMF.mem_support_map_iff] at hv
  obtain ⟨a, _, rfl⟩ := hv
  intro x
  unfold hardVec
  split_ifs <;> positivity

lemma space_bound (s m c : ℕ) (n : ℕ) (h : (m + 1) ^ s ≤ n) (hc : n ≤ 2 ^ c) :
    (s : ENNReal) * ENNReal.ofReal (Real.logb 2 ((m : ℝ) + 1)) ≤ (c : ENNReal) := by
  have h1 : (s : ℝ) * Real.logb 2 ((m : ℝ) + 1) ≤ c := by
    rw [← Real.logb_pow, Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
      Real.rpow_natCast]
    exact_mod_cast h.trans hc
  rw [← ENNReal.ofReal_natCast s, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_natCast c]
  exact ENNReal.ofReal_le_ofReal h1

end EuclidDiamStream.Dev.L39

namespace EuclidDiamStream

open EuclidDiamStream.Dev.L39 Matrix in
theorem chk_lemma_3_9 :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ δ : ℝ, 0 < δ → ∀ c : ℝ, 1 < c → ∀ n : ℕ, 2 ≤ n →
      ∀ Δ : ℕ, 1 ≤ Δ → ∀ P U : ℕ+,
      ∀ (R W : Type) [Fintype R] (A : StreamAlg (Point (hardDim n c) Δ) R W),
        A.Solves (hardScale n c) c n δ →
        ∀ m : ℕ, 1 ≤ m →
          ∃ (s lam : ℕ) (T : Matrix (Fin s) (Point (hardDim n c) Δ) ℤ) (Dec : (Fin s → ℤ) → Bool),
            IsLinearSketch T lam ∧
            (lam : ℝ) ≤ K₁ * (((m : ℝ) ^ 2 * (Fintype.card (Point (hardDim n c) Δ) : ℝ)) ^
              ((Fintype.card (Point (hardDim n c) Δ) : ℝ) / 2)) ∧
            (s : ENNReal) * ENNReal.ofReal (Real.logb 2 ((m : ℝ) + 1)) ≤
              ((A.spaceComplexity m : ℕ∞) : ENNReal) ∧
            hardError n c Δ P U T Dec ≤
              ENNReal.ofReal (K₂ * δ) +
                (hardDist n c Δ P U).toOuterMeasure {v | diamGap (hardScale n c) c n v = none} := by
  classical
  obtain ⟨K, hK, leaf⟩ := EuclidDiamStream.path_independent_reduction_scaled
  refine ⟨1, K, one_pos, hK, ?_⟩
  intro δ hδ c hc n hn Δ hΔ P U R W _ A hA m hm
  obtain ⟨R', W', _, B, hPI, hspace, herr⟩ := leaf δ hδ c hc n hn Δ hΔ P U R W A hA m hm
  have hB : PI B.toTurnstileAlg := hPI
  have hN : 1 ≤ Fintype.card (Point (hardDim n c) Δ) := Fintype.card_pos
  have hbase : (1 : ℝ) ≤ (m : ℝ) ^ 2 * (Fintype.card (Point (hardDim n c) Δ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h2 : (1 : ℝ) ≤ (Fintype.card (Point (hardDim n c) Δ) : ℝ) := by exact_mod_cast hN
    nlinarith [one_le_pow₀ (n := 2) h1]
  have hbound : (1 : ℝ) ≤ ((m : ℝ) ^ 2 * (Fintype.card (Point (hardDim n c) Δ) : ℝ)) ^
      ((Fintype.card (Point (hardDim n c) Δ) : ℝ) / 2) :=
    Real.one_le_rpow hbase (by positivity)
  by_cases hfin : (B.reachable m).Finite
  swap
  · have hAtop : A.spaceComplexity m = ⊤ := by
      have : B.spaceComplexity m = ⊤ := by
        unfold StreamAlg.spaceComplexity
        rw [if_neg hfin]
      rw [this] at hspace
      exact top_le_iff.1 hspace
    let e := (Fintype.equivFin (Point (hardDim n c) Δ)).symm
    refine ⟨Fintype.card (Point (hardDim n c) Δ), 1,
      Matrix.of (fun i x => if x = e i then 1 else 0),
      fun t => decide (diamGap (hardScale n c) c n (fun x => t (e.symm x)) = some true),
      ?_, ?_, ?_, ?_⟩
    · intro i x
      simp only [of_apply]
      split_ifs <;> simp
    · rw [one_mul, Nat.cast_one]
      exact hbound
    · rw [hAtop]
      simp
    · refine le_trans ?_ le_add_self
      unfold hardError
      refine (hardDist n c Δ P U).toOuterMeasure.mono ?_
      intro v hv
      have hmv : (fun x => (Matrix.of (fun i x => if x = e i then (1 : ℤ) else 0) *ᵥ v)
          (e.symm x)) = v := by
        funext x
        simp [mulVec, dotProduct]
      simp only [Set.mem_ofPred_eq, hmv] at hv ⊢
      rcases h : diamGap (hardScale n c) c n v with _ | b
      · rfl
      · rw [h] at hv
        cases b <;> simp at hv
  · have hdata := fun ρ : R' => seed_sketch B.toTurnstileAlg hB ρ m hm
    choose s T k hk hTb hker hcount using hdata
    set kk : ℕ := ∏ ρ, k ρ with hkk
    have hkkpos : 1 ≤ kk := Finset.prod_pos (fun ρ _ => hk ρ)
    have hsig : ∀ v : Point (hardDim n c) Δ → ℤ, (∀ x, 0 ≤ v x) →
        BoolCSPDel.IsLegal (stream true ((kk : ℤ) • v)) ∧
          BoolCSPDel.freq (stream true ((kk : ℤ) • v)) = (kk : ℤ) • v := by
      intro v hv
      refine ⟨legal_stream_true _, freq_stream_true _ (fun x => ?_)⟩
      rw [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (hv x)
    have h3 := herr kk hkkpos (fun v => stream true ((kk : ℤ) • v)) hsig
    obtain ⟨ρ, hρ, hgood⟩ := exists_good_seed B.μ (hardDist n c Δ P U)
      (fun ρ v => diamGap (hardScale n c) c n v ≠ none ∧
        some (B.out ρ (B.toTurnstileAlg.run ρ (stream true ((kk : ℤ) • v))))
          ≠ diamGap (hardScale n c) c n v) _ h3
    set lam : ℕ := ⌊((m : ℝ) ^ 2 * (Fintype.card (Point (hardDim n c) Δ) : ℝ)) ^
      ((Fintype.card (Point (hardDim n c) Δ) : ℝ) / 2)⌋₊ with hlam
    let Dec : (Fin (s ρ) → ℤ) → Bool := fun t =>
      if h : ∃ v : Point (hardDim n c) Δ → ℤ, (∀ x, 0 ≤ v x) ∧ T ρ *ᵥ v = t then
        B.out ρ (f B.toTurnstileAlg ρ ((kk : ℤ) • h.choose)) else false
    refine ⟨s ρ, lam, T ρ, Dec, ?_, ?_, ?_, ?_⟩
    · intro i x
      have h1 : (T ρ i x).natAbs ≤ lam := by
        rw [hlam]
        apply Nat.le_floor
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact hTb ρ i x
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    · rw [one_mul]
      exact Nat.floor_le (le_trans zero_le_one hbound)
    · have h1 : (m + 1) ^ s ρ ≤ (B.reachable m).ncard := by
        apply hcount ρ _ hfin
        intro u hu hum
        refine ⟨stream true u, legal_stream_true _, ?_, ρ, hρ, rfl⟩
        intro x
        rw [freq_stream_true u hu]
        exact hum x
      have h2 := space_bound (s ρ) m (Nat.clog 2 (B.reachable m).ncard) _ h1
        (Nat.le_pow_clog one_lt_two _)
      have h4 : B.spaceComplexity m = (Nat.clog 2 (B.reachable m).ncard : ℕ) := by
        unfold StreamAlg.spaceComplexity
        rw [if_pos hfin]
      rw [h4] at hspace
      refine h2.trans ?_
      rw [← ENat.toENNReal_coe]
      exact ENat.toENNReal_le.2 hspace
    · unfold hardError
      rw [← PMF.toOuterMeasure_apply_inter_support]
      refine le_trans ((hardDist n c Δ P U).toOuterMeasure.mono
        (s₂ := {v | diamGap (hardScale n c) c n v ≠ none ∧
            some (B.out ρ (B.toTurnstileAlg.run ρ (stream true ((kk : ℤ) • v))))
              ≠ diamGap (hardScale n c) c n v} ∪ {v | diamGap (hardScale n c) c n v = none}) ?_)
        (le_trans (MeasureTheory.measure_union_le _ _) (add_le_add hgood le_rfl))
      rintro v ⟨hv, hsupp⟩
      have hv0 := hardDist_support_nonneg n c Δ P U v hsupp
      by_cases hnone : diamGap (hardScale n c) c n v = none
      · exact Or.inr hnone
      refine Or.inl ⟨hnone, ?_⟩
      have hex : ∃ v' : Point (hardDim n c) Δ → ℤ, (∀ x, 0 ≤ v' x) ∧ T ρ *ᵥ v' = T ρ *ᵥ v :=
        ⟨v, hv0, rfl⟩
      have hDec : Dec (T ρ *ᵥ v)
          = B.out ρ (B.toTurnstileAlg.run ρ (stream true ((kk : ℤ) • v))) := by
        simp only [Dec, dif_pos hex]
        obtain ⟨hc0, hcT⟩ := hex.choose_spec
        have h1 := hker ρ _ _ hcT
        have h2 : (kk : ℤ) • (hex.choose - v) ∈ Hgrp hB ρ := by
          obtain ⟨q, hq⟩ : k ρ ∣ kk := Finset.dvd_prod_of_mem k (Finset.mem_univ ρ)
          rw [hq, Nat.cast_mul, mul_comm, mul_smul]
          exact zsmul_mem h1 _
        rw [smul_sub] at h2
        have hnn : ∀ w : Point (hardDim n c) Δ → ℤ, (∀ x, 0 ≤ w x) →
            ∀ x, 0 ≤ ((kk : ℤ) • w) x := by
          intro w hw x
          rw [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (by positivity) (hw x)
        exact congrArg (B.out ρ) (f_eq_of_mem hB ρ _ _ (hnn _ hc0) (hnn _ hv0) h2)
      rw [← hDec]
      exact hv

end EuclidDiamStream
end

theorem solution : type_of% @EuclidDiamStream.chk_lemma_3_9 := @EuclidDiamStream.chk_lemma_3_9
