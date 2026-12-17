-- Prove2me | solution 1 for JezernikReineke2026.thm_3_3
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-16T15:03:41.34185+00:00
-- url     : https://prove2.me/submissions/f54d4906-e032-441d-8e7c-c458dbc5e236

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

open JezernikReineke2026 Module Finset

section
variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

instance jr_finite_sub (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [Finite V] :
    Finite (Submodule K V) :=
  Finite.of_injective (fun U => (U : Set V)) SetLike.coe_injective

lemma jr_two_le : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
  exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)

/-- Number of `d`-dimensional subspaces, via linearly independent tuples. -/
lemma jr_card_sub (V : Type*) [AddCommGroup V] [Module F V] [Finite V] (d : ℕ)
    (hd : d ≤ finrank F V) :
    Nat.card {U : Submodule F V // finrank F U = d} *
        ∏ i : Fin d, (Fintype.card F ^ d - Fintype.card F ^ i.val) =
      ∏ i : Fin d, (Fintype.card F ^ finrank F V - Fintype.card F ^ i.val) := by
  classical
  have : Fintype (Submodule F V) := Fintype.ofFinite _
  have e : {s : Fin d → V // LinearIndependent F s} ≃
      Σ U : {U : Submodule F V // finrank F U = d}, {t : Fin d → U.1 // LinearIndependent F t} :=
    { toFun := fun s =>
        ⟨⟨Submodule.span F (Set.range s.1), by
            rw [finrank_span_eq_card s.2, Fintype.card_fin]⟩,
          ⟨fun i => ⟨s.1 i, Submodule.subset_span ⟨i, rfl⟩⟩,
            LinearIndependent.of_comp (Submodule.subtype _) s.2⟩⟩
      invFun := fun p => ⟨fun i => (p.2.1 i : V),
        p.2.2.map' p.1.1.subtype (Submodule.ker_subtype _)⟩
      left_inv := fun s => rfl
      right_inv := by
        rintro ⟨⟨U, hU⟩, ⟨t, ht⟩⟩
        have hsp : Submodule.span F (Set.range fun i => (t i : V)) = U := by
          have h1 : LinearIndependent F (fun i => (t i : V)) :=
            ht.map' U.subtype (Submodule.ker_subtype _)
          apply Submodule.eq_of_le_of_finrank_eq
          · rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            exact (t i).2
          · rw [finrank_span_eq_card h1, Fintype.card_fin, hU]
        have aux : ∀ (U' : Submodule F V) (h' : finrank F U' = d) (t' : Fin d → U')
            (ht' : LinearIndependent F t'), U' = U → (∀ i, (t' i : V) = (t i : V)) →
            (⟨⟨U', h'⟩, ⟨t', ht'⟩⟩ : Σ U : {U : Submodule F V // finrank F U = d},
              {t : Fin d → U.1 // LinearIndependent F t}) = ⟨⟨U, hU⟩, ⟨t, ht⟩⟩ := by
          intro U' h' t' ht' hUU htt
          subst hUU
          have : t' = t := funext fun i => Subtype.ext (htt i)
          subst this
          rfl
        exact aux _ _ _ _ hsp (fun _ => rfl) }
  have h := Nat.card_congr e
  rw [card_linearIndependent hd, Nat.card_sigma] at h
  have h2 : ∀ U : {U : Submodule F V // finrank F U = d},
      Nat.card {t : Fin d → U.1 // LinearIndependent F t} =
        ∏ i : Fin d, (Fintype.card F ^ d - Fintype.card F ^ i.val) := by
    intro U
    have := card_linearIndependent (K := F) (V := U.1) (k := d) (le_of_eq U.2.symm)
    rw [U.2] at this
    exact this
  simp only [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  rw [Nat.card_eq_fintype_card]
  exact h.symm

noncomputable def jrA (q : ℝ) (m j : ℕ) : ℝ := ∏ i ∈ range j, (1 - q ^ i / q ^ m)

noncomputable def jrP (q : ℝ) (j : ℕ) : ℝ := ∏ i ∈ range j, (1 - (q ^ (i + 1))⁻¹)⁻¹

lemma jr_card_sub_real (V : Type*) [AddCommGroup V] [Module F V] [Finite V] (m j : ℕ)
    (hm : finrank F V = m) (hj : j ≤ m) :
    (Nat.card {U : Submodule F V // finrank F U = j} : ℝ) =
      (Fintype.card F : ℝ) ^ (j * (m - j)) * jrA (Fintype.card F) m j * jrP (Fintype.card F) j := by
  have hq := jr_two_le F
  have h := jr_card_sub F V j (hm ▸ hj)
  rw [hm] at h
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hcast : ∀ a : ℕ, j ≤ a →
      ((∏ i : Fin j, (Fintype.card F ^ a - Fintype.card F ^ i.val) : ℕ) : ℝ)
        = ∏ i ∈ range j, ((Fintype.card F : ℝ) ^ a - (Fintype.card F : ℝ) ^ i) := by
    intro a ha
    rw [Fin.prod_univ_eq_prod_range (fun i => Fintype.card F ^ a - Fintype.card F ^ i) j,
      Nat.cast_prod]
    refine prod_congr rfl fun i hi => ?_
    have : i ≤ a := le_of_lt (lt_of_lt_of_le (mem_range.mp hi) ha)
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) this)]
    push_cast; ring
  have hR := congrArg (fun x : ℕ => (x : ℝ)) h
  simp only [Nat.cast_mul] at hR
  rw [hcast j le_rfl, hcast m hj] at hR
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  have hq0 : 0 < q := by linarith
  have hlt : ∀ i ∈ range j, q ^ i / q ^ j < 1 := by
    intro i hi
    rw [div_lt_one (pow_pos hq0 _)]
    exact pow_lt_pow_right₀ (by linarith) (mem_range.mp hi)
  have hden : (∏ i ∈ range j, (q ^ j - q ^ i)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i hi => ?_
    have : q ^ i < q ^ j := pow_lt_pow_right₀ (by linarith) (mem_range.mp hi)
    exact sub_ne_zero.mpr this.ne'
  have hP : jrP q j = ∏ i ∈ range j, (1 - q ^ i / q ^ j)⁻¹ := by
    unfold jrP
    rw [← prod_range_reflect (fun i => (1 - q ^ i / q ^ j)⁻¹) j]
    refine prod_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have : q ^ j = q ^ (j - 1 - i) * q ^ (i + 1) := by
      rw [← pow_add]; congr 1; omega
    have h0 : q ^ (j - 1 - i) ≠ 0 := (pow_pos hq0 _).ne'
    rw [this, div_mul_cancel_left₀ h0]
  have key : (∏ i ∈ range j, (q ^ m - q ^ i)) =
      (q ^ (j * (m - j)) * jrA q m j * jrP q j) * ∏ i ∈ range j, (q ^ j - q ^ i) := by
    have hpow : q ^ (j * (m - j)) = ∏ i ∈ range j, q ^ (m - j) := by
      rw [prod_const, card_range, ← pow_mul, Nat.mul_comm]
    rw [hP, hpow]
    unfold jrA
    rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have h1 : 1 - q ^ i / q ^ j ≠ 0 := by
      have := hlt i hi
      exact sub_ne_zero.mpr this.ne'
    have h2 : q ^ m = q ^ (m - j) * q ^ j := by
      rw [← pow_add]; congr 1; omega
    have hj0 : q ^ j ≠ 0 := (pow_pos hq0 _).ne'
    have hm0 : q ^ (m - j) ≠ 0 := (pow_pos hq0 _).ne'
    have h3 : q ^ j - q ^ i = q ^ j * (1 - q ^ i / q ^ j) := by
      field_simp
    rw [h3, h2]
    generalize hx : 1 - q ^ i / q ^ j = x at h1 ⊢
    field_simp
  rw [key] at hR
  exact mul_right_cancel₀ hden hR

lemma jr_card_mat (n : ℕ) (U W : Submodule F (Fin n → F)) :
    Nat.card {M : Matrix (Fin n) (Fin n) F // U.map (Matrix.toLin' M) ≤ W} *
        Fintype.card F ^ (finrank F U * (n - finrank F W)) =
      Fintype.card F ^ (n * n) := by
  classical
  let φ : Matrix (Fin n) (Fin n) F →ₗ[F] (U →ₗ[F] ((Fin n → F) ⧸ W)) :=
    { toFun := fun M => W.mkQ ∘ₗ Matrix.toLin' M ∘ₗ U.subtype
      map_add' := fun a b => by
        ext x
        simp
      map_smul' := fun c a => by
        ext x
        simp }
  have hsurj : Function.Surjective φ := by
    intro g
    obtain ⟨h, hh⟩ := Module.projective_lifting_property W.mkQ g (Submodule.mkQ_surjective W)
    obtain ⟨f, hf⟩ := LinearMap.exists_extend h
    refine ⟨LinearMap.toMatrix' f, ?_⟩
    change W.mkQ ∘ₗ Matrix.toLin' (LinearMap.toMatrix' f) ∘ₗ U.subtype = g
    rw [Matrix.toLin'_toMatrix', hf, hh]
  have e : {M : Matrix (Fin n) (Fin n) F // U.map (Matrix.toLin' M) ≤ W} ≃ LinearMap.ker φ := by
    refine Equiv.subtypeEquivRight fun M => ?_
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      apply LinearMap.ext
      intro x
      change W.mkQ (Matrix.toLin' M x.1) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact h (Submodule.mem_map_of_mem x.2)
    · intro h
      rintro _ ⟨x, hx, rfl⟩
      have := LinearMap.congr_fun h ⟨x, hx⟩
      change W.mkQ (Matrix.toLin' M x) = 0 at this
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  have hr : finrank F (LinearMap.range φ) = finrank F U * (n - finrank F W) := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_linearMap,
      Submodule.finrank_quotient, finrank_fin_fun]
  have htot := LinearMap.finrank_range_add_finrank_ker φ
  rw [hr, Module.finrank_matrix, finrank_self, mul_one, Fintype.card_fin] at htot
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    ← pow_add, Nat.add_comm, htot]

lemma jr_card_pairs (n d e : ℕ) (hde : d ≤ e) (hen : e ≤ n) :
    (Nat.card {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
        finrank F p.1 = d ∧ finrank F p.2 = e ∧ p.1 ≤ p.2} : ℝ) =
      ((Fintype.card F : ℝ) ^ (e * (n - e)) * jrA (Fintype.card F) n e * jrP (Fintype.card F) e) *
      ((Fintype.card F : ℝ) ^ (d * (e - d)) * jrA (Fintype.card F) e d * jrP (Fintype.card F) d) := by
  classical
  have : Fintype (Submodule F (Fin n → F)) := Fintype.ofFinite _
  have eq1 : {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
        finrank F p.1 = d ∧ finrank F p.2 = e ∧ p.1 ≤ p.2} ≃
      Σ W : {W : Submodule F (Fin n → F) // finrank F W = e},
        {U : Submodule F W.1 // finrank F U = d} :=
    { toFun := fun p => ⟨⟨p.1.2, p.2.2.1⟩, ⟨p.1.1.comap p.1.2.subtype, by
          rw [(Submodule.comapSubtypeEquivOfLe p.2.2.2).finrank_eq]; exact p.2.1⟩⟩
      invFun := fun s => ⟨(s.2.1.map s.1.1.subtype, s.1.1),
          by rw [Submodule.finrank_map_subtype_eq]; exact s.2.2, s.1.2,
          Submodule.map_subtype_le _ _⟩
      left_inv := by
        rintro ⟨⟨U, W⟩, h1, h2, h3⟩
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        change (U.comap W.subtype).map W.subtype = U
        rw [Submodule.map_comap_subtype]
        exact inf_eq_right.mpr h3
      right_inv := by
        rintro ⟨⟨W, hW⟩, ⟨U, hU⟩⟩
        have : (U.map W.subtype).comap W.subtype = U :=
          Submodule.comap_map_eq_of_injective (Submodule.injective_subtype W) U
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        exact this }
  rw [Nat.card_congr eq1, Nat.card_sigma, Nat.cast_sum]
  have h2 : ∀ W : {W : Submodule F (Fin n → F) // finrank F W = e},
      (Nat.card {U : Submodule F W.1 // finrank F U = d} : ℝ) =
      (Fintype.card F : ℝ) ^ (d * (e - d)) * jrA (Fintype.card F) e d * jrP (Fintype.card F) d :=
    fun W => jr_card_sub_real F W.1 e d W.2 hde
  simp only [h2, sum_const, card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card,
    jr_card_sub_real F (Fin n → F) n e (finrank_fin_fun F) hen]

lemma jr_mean (k n d e : ℕ) (hde : d ≤ e) (hen : e ≤ n) :
    mean F k n (fun T => (numSubreps F T d e : ℝ)) =
      (Fintype.card F : ℝ) ^ (Eform k n d e) *
        (jrA (Fintype.card F) n e * jrA (Fintype.card F) e d) *
        (jrP (Fintype.card F) e * jrP (Fintype.card F) d) := by
  classical
  have : Fintype (Submodule F (Fin n → F)) := Fintype.ofFinite _
  have hq := jr_two_le F
  have hq0 : (0 : ℝ) < Fintype.card F := by linarith
  set P := (univ : Finset (Submodule F (Fin n → F) × Submodule F (Fin n → F))).filter
    (fun p => finrank F p.1 = d ∧ finrank F p.2 = e ∧ p.1 ≤ p.2) with hPdef
  have hPcard : (P.card : ℝ) =
      ((Fintype.card F : ℝ) ^ (e * (n - e)) * jrA (Fintype.card F) n e * jrP (Fintype.card F) e) *
      ((Fintype.card F : ℝ) ^ (d * (e - d)) * jrA (Fintype.card F) e d * jrP (Fintype.card F) d) := by
    rw [← jr_card_pairs F n d e hde hen, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hnum : ∀ T : Fin k → Matrix (Fin n) (Fin n) F,
      (numSubreps F T d e : ℝ) =
        ∑ p ∈ P, if (∀ i, p.1.map (Matrix.toLin' (T i)) ≤ p.2) then (1 : ℝ) else 0 := by
    intro T
    rw [sum_boole, hPdef, filter_filter]
    unfold numSubreps IsSubrep
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2
    apply filter_congr
    intro p _
    constructor
    · rintro ⟨a, b, c, d'⟩; exact ⟨⟨a, b, c⟩, d'⟩
    · rintro ⟨⟨a, b, c⟩, d'⟩; exact ⟨a, b, c, d'⟩
  have hcount : ∀ p ∈ P,
      (∑ T : Fin k → Matrix (Fin n) (Fin n) F,
        if (∀ i, p.1.map (Matrix.toLin' (T i)) ≤ p.2) then (1 : ℝ) else 0) =
      (Fintype.card (Fin k → Matrix (Fin n) (Fin n) F) : ℝ) /
        (Fintype.card F : ℝ) ^ (k * d * (n - e)) := by
    intro p hp
    rw [hPdef, mem_filter] at hp
    obtain ⟨_, h1, h2, _⟩ := hp
    rw [sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Nat.card_congr (Equiv.subtypePiEquivPi
        (p := fun _ : Fin k => fun M : Matrix (Fin n) (Fin n) F => p.1.map (Matrix.toLin' M) ≤ p.2)),
      Nat.card_pi, prod_const, card_univ, Fintype.card_fin]
    have hm := jr_card_mat F n p.1 p.2
    rw [h1, h2] at hm
    have hall : Fintype.card (Fin k → Matrix (Fin n) (Fin n) F) =
        (Fintype.card F ^ (n * n)) ^ k := by
      rw [Fintype.card_fun, Fintype.card_fin]
      congr 1
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
        Nat.card_eq_fintype_card, Module.finrank_matrix, finrank_self, mul_one, Fintype.card_fin]
    rw [eq_div_iff (pow_ne_zero _ hq0.ne'), hall]
    have hk : k * d * (n - e) = (d * (n - e)) * k := by ring
    rw [hk, pow_mul]
    have := congrArg (fun x : ℕ => ((x ^ k : ℕ) : ℝ)) hm
    simp only [mul_pow, Nat.cast_mul, Nat.cast_pow] at this ⊢
    exact this
  have hE : (Fintype.card F : ℝ) ^ (Eform k n d e) =
      (Fintype.card F : ℝ) ^ (e * (n - e)) * (Fintype.card F : ℝ) ^ (d * (e - d)) /
        (Fintype.card F : ℝ) ^ (k * d * (n - e)) := by
    have : Eform k n d e =
        ((e * (n - e) + d * (e - d) : ℕ) : ℝ) - ((k * d * (n - e) : ℕ) : ℝ) := by
      unfold Eform
      push_cast [Nat.cast_sub hde, Nat.cast_sub hen]
      ring
    rw [this, Real.rpow_sub hq0, Real.rpow_natCast, Real.rpow_natCast, pow_add]
  have hN : (Fintype.card (Fin k → Matrix (Fin n) (Fin n) F) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold mean
  simp only [hnum]
  rw [sum_comm, sum_congr rfl hcount, sum_const, nsmul_eq_mul, hPcard, hE]
  field_simp

lemma jr_A_le_one (q : ℝ) (hq : 2 ≤ q) (m j : ℕ) (hj : j ≤ m) :
    0 ≤ jrA q m j ∧ jrA q m j ≤ 1 := by
  have h : ∀ i ∈ range j, 0 ≤ 1 - q ^ i / q ^ m ∧ 1 - q ^ i / q ^ m ≤ 1 := by
    intro i hi
    have hi' := mem_range.mp hi
    have h1 : q ^ i / q ^ m ≤ 1 := by
      rw [div_le_one (pow_pos (by linarith) _)]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : 0 ≤ q ^ i / q ^ m := div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    constructor <;> linarith
  exact ⟨prod_nonneg fun i hi => (h i hi).1, prod_le_one (fun i hi => (h i hi).1) fun i hi => (h i hi).2⟩

lemma jr_A_ge (q : ℝ) (hq : 2 ≤ q) (m j : ℕ) (hj : j ≤ m) :
    1 - q ^ j / q ^ m ≤ jrA q m j := by
  induction j with
  | zero =>
      have : (0:ℝ) ≤ q ^ 0 / q ^ m := div_nonneg (by norm_num) (pow_nonneg (by linarith) _)
      simp only [jrA, range_zero, prod_empty]
      linarith
  | succ j ih =>
      have ih' := ih (by omega)
      have hx1 : q ^ j / q ^ m ≤ 1 := by
        rw [div_le_one (pow_pos (by linarith) _)]
        exact pow_le_pow_right₀ (by linarith) (by omega)
      have hx0 : 0 ≤ q ^ j / q ^ m := div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
      have hstep : q ^ (j + 1) / q ^ m = q * (q ^ j / q ^ m) := by rw [pow_succ]; ring
      have hsucc : jrA q m (j + 1) = jrA q m j * (1 - q ^ j / q ^ m) := by
        unfold jrA; rw [prod_range_succ]
      have h1 : (1 - q ^ j / q ^ m) * (1 - q ^ j / q ^ m) ≤ jrA q m j * (1 - q ^ j / q ^ m) :=
        mul_le_mul_of_nonneg_right ih' (by linarith)
      rw [hsucc, hstep]
      nlinarith [mul_le_mul_of_nonneg_right hq hx0, sq_nonneg (q ^ j / q ^ m)]

lemma jr_factor (q : ℝ) (hq : 2 ≤ q) (i : ℕ) :
    0 ≤ (q ^ (i + 1))⁻¹ ∧ (q ^ (i + 1))⁻¹ ≤ 1 / 2 := by
  have h2 : (2:ℝ) ≤ q ^ (i + 1) := le_trans hq (le_self_pow₀ (by linarith) (by omega))
  refine ⟨inv_nonneg.mpr (by linarith), ?_⟩
  rw [one_div]
  exact inv_anti₀ (by norm_num) h2

lemma jr_P_one_le (q : ℝ) (hq : 2 ≤ q) (i : ℕ) : 1 ≤ (1 - (q ^ (i + 1))⁻¹)⁻¹ := by
  obtain ⟨h0, h1⟩ := jr_factor q hq i
  exact (one_le_inv₀ (by linarith)).mpr (by linarith)

lemma jr_P_mono (q : ℝ) (hq : 2 ≤ q) : Monotone (jrP q) := by
  refine monotone_nat_of_le_succ fun j => ?_
  unfold jrP
  rw [prod_range_succ]
  exact le_mul_of_one_le_right
    (prod_nonneg fun i _ => le_trans zero_le_one (jr_P_one_le q hq i)) (jr_P_one_le q hq j)

lemma jr_P_nonneg (q : ℝ) (hq : 2 ≤ q) (j : ℕ) : 0 ≤ jrP q j :=
  prod_nonneg fun i _ => le_trans zero_le_one (jr_P_one_le q hq i)

lemma jr_P_bdd (q : ℝ) (hq : 2 ≤ q) : BddAbove (Set.range (jrP q)) := by
  have key : ∀ j, jrP q j ≤ Real.exp (2 * (1 - (q ^ j)⁻¹)) := by
    intro j
    induction j with
    | zero => simp [jrP]
    | succ j ih =>
        obtain ⟨h0, h1⟩ := jr_factor q hq j
        have hf : (1 - (q ^ (j + 1))⁻¹)⁻¹ ≤ Real.exp (2 * (q ^ (j + 1))⁻¹) := by
          refine le_trans ?_ (Real.add_one_le_exp _)
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          nlinarith
        have hs : jrP q (j + 1) = jrP q j * (1 - (q ^ (j + 1))⁻¹)⁻¹ := by
          unfold jrP; rw [prod_range_succ]
        rw [hs]
        refine le_trans (mul_le_mul ih hf (le_trans zero_le_one (jr_P_one_le q hq j))
          (Real.exp_pos _).le) ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        have h2 : 2 * (q ^ (j + 1))⁻¹ ≤ (q ^ j)⁻¹ := by
          have hp : (0:ℝ) ≤ (q ^ j)⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
          have : (q ^ (j + 1))⁻¹ = (q ^ j)⁻¹ * q⁻¹ := by rw [pow_succ, mul_inv]
          have hqi : q⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hq
          rw [this]
          nlinarith [mul_le_mul_of_nonneg_left hqi hp]
        linarith
  refine ⟨Real.exp 2, ?_⟩
  rintro _ ⟨j, rfl⟩
  refine le_trans (key j) (Real.exp_le_exp.mpr ?_)
  have : (0:ℝ) ≤ (q ^ j)⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
  linarith

lemma jr_Cq_eq (q : ℝ) : Cq q = ⨆ N, jrP q N := by
  unfold Cq jrP
  refine iSup_congr fun N => prod_congr rfl fun i _ => ?_
  rw [zpow_neg]
  norm_cast

end

lemma jr_l31 (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    (∀ n d e : ℕ, d ≤ e → e ≤ n →
      mean F k n (fun T => (numSubreps F T d e : ℝ)) ≤
        Cq (Fintype.card F) ^ 2 * (Fintype.card F : ℝ) ^ (Eform k n d e)) ∧
    ∀ δ > 0, ∃ N : ℕ, ∀ n d e : ℕ, d ≤ e → e ≤ n → N ≤ d → N ≤ e - d → N ≤ n - e →
      (1 - δ) * (Cq (Fintype.card F) ^ 2 * (Fintype.card F : ℝ) ^ (Eform k n d e)) ≤
        mean F k n (fun T => (numSubreps F T d e : ℝ)) := by
  have hq := jr_two_le F
  have hC := jr_Cq_eq (Fintype.card F : ℝ)
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  have hq0 : 0 < q := by linarith
  have hbdd := jr_P_bdd q hq
  have hPle : ∀ j, jrP q j ≤ Cq q := fun j => hC ▸ le_ciSup hbdd j
  have hC1 : 1 ≤ Cq q := by
    have := hPle 0
    simpa [jrP] using this
  have hC0 : 0 ≤ Cq q := by linarith
  constructor
  · intro n d e hde hen
    rw [jr_mean F k n d e hde hen, ← hqdef]
    have hE : 0 ≤ q ^ (Eform k n d e) := Real.rpow_nonneg hq0.le _
    have a1 := jr_A_le_one q hq n e hen
    have a2 := jr_A_le_one q hq e d hde
    have hA : jrA q n e * jrA q e d ≤ 1 := mul_le_one₀ a1.2 a2.1 a2.2
    have hA0 : 0 ≤ jrA q n e * jrA q e d := mul_nonneg a1.1 a2.1
    have hPP : jrP q e * jrP q d ≤ Cq q ^ 2 := by
      rw [sq]; exact mul_le_mul (hPle e) (hPle d) (jr_P_nonneg q hq d) hC0
    have hPP0 : 0 ≤ jrP q e * jrP q d := mul_nonneg (jr_P_nonneg q hq e) (jr_P_nonneg q hq d)
    calc q ^ (Eform k n d e) * (jrA q n e * jrA q e d) * (jrP q e * jrP q d)
        ≤ q ^ (Eform k n d e) * 1 * Cq q ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA hE) hPP hPP0 (by rw [mul_one]; exact hE)
      _ = Cq q ^ 2 * q ^ (Eform k n d e) := by ring
  · intro δ hδ
    set η : ℝ := min (δ / 4) (1 / 4) with hη
    have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
    have hη4 : η ≤ 1 / 4 := min_le_right _ _
    have hηδ : 4 * η ≤ δ := by
      have : η ≤ δ / 4 := min_le_left _ _
      linarith
    obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one hη0 (show q⁻¹ < 1 from inv_lt_one_of_one_lt₀ (by linarith))
    have hlt : (1 - η) * Cq q < ⨆ N, jrP q N := by
      rw [← hC]
      nlinarith [mul_pos hη0 (lt_of_lt_of_le one_pos hC1)]
    obtain ⟨N1, hN1⟩ := exists_lt_of_lt_ciSup hlt
    refine ⟨max N0 N1, fun n d e hde hen hNd hNed hNne => ?_⟩
    rw [jr_mean F k n d e hde hen, ← hqdef]
    have hE : 0 ≤ q ^ (Eform k n d e) := Real.rpow_nonneg hq0.le _
    have hA : ∀ m j : ℕ, j ≤ m → N0 ≤ m - j → 1 - η ≤ jrA q m j := by
      intro m j hj hN
      refine le_trans ?_ (jr_A_ge q hq m j hj)
      have h1 : q ^ j / q ^ m = q⁻¹ ^ (m - j) := by
        have : q ^ m = q ^ j * q ^ (m - j) := by rw [← pow_add]; congr 1; omega
        rw [this, inv_pow, div_mul_cancel_left₀ (pow_pos hq0 _).ne']
      have h2 : q⁻¹ ^ (m - j) ≤ q⁻¹ ^ N0 :=
        pow_le_pow_of_le_one (inv_nonneg.mpr hq0.le) (inv_le_one_of_one_le₀ (by linarith)) hN
      rw [h1]
      linarith
    have hP : ∀ j, N1 ≤ j → (1 - η) * Cq q ≤ jrP q j := fun j hj =>
      le_trans hN1.le (jr_P_mono q hq hj)
    have a1 := hA n e hen (le_trans (le_max_left _ _) hNne)
    have a2 := hA e d hde (le_trans (le_max_left _ _) hNed)
    have p1 := hP e (le_trans (le_max_right _ _) (le_trans hNd hde))
    have p2 := hP d (le_trans (le_max_right _ _) hNd)
    have h1η : 0 ≤ 1 - η := by linarith
    have hAA : (1 - η) * (1 - η) ≤ jrA q n e * jrA q e d :=
      mul_le_mul a1 a2 h1η (le_trans h1η a1)
    have hPP : ((1 - η) * Cq q) * ((1 - η) * Cq q) ≤ jrP q e * jrP q d :=
      mul_le_mul p1 p2 (mul_nonneg h1η hC0) (jr_P_nonneg q hq e)
    have h4 : 1 - δ ≤ (1 - η) ^ 4 := by
      have := one_add_mul_le_pow (show (-2:ℝ) ≤ -η by linarith) 4
      push_cast at this
      rw [← sub_eq_add_neg] at this
      linarith
    have hX : 0 ≤ Cq q ^ 2 * q ^ (Eform k n d e) := mul_nonneg (sq_nonneg _) hE
    calc (1 - δ) * (Cq q ^ 2 * q ^ (Eform k n d e))
        ≤ (1 - η) ^ 4 * (Cq q ^ 2 * q ^ (Eform k n d e)) := mul_le_mul_of_nonneg_right h4 hX
      _ = q ^ (Eform k n d e) * ((1 - η) * (1 - η)) * (((1 - η) * Cq q) * ((1 - η) * Cq q)) := by
          ring
      _ ≤ q ^ (Eform k n d e) * (jrA q n e * jrA q e d) * (jrP q e * jrP q d) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hAA hE) hPP
            (mul_nonneg (mul_nonneg h1η hC0) (mul_nonneg h1η hC0))
            (mul_nonneg hE (le_trans (mul_nonneg h1η h1η) hAA))

lemma jr_eps (k : ℕ) (hk : 2 ≤ k) :
    0 < epsOpt k ∧ epsOpt k < 1 ∧ epsOpt k < epsHat k ∧ epsOpt k + epsHat k = k + 1 ∧
      epsOpt k * epsHat k = k - 1 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hD : (0:ℝ) ≤ (k : ℝ) ^ 2 - 2 * k + 5 := by nlinarith
  have hs2 := Real.sq_sqrt hD
  have hs0 := Real.sqrt_nonneg ((k : ℝ) ^ 2 - 2 * k + 5)
  unfold epsHat epsOpt
  set s := Real.sqrt ((k : ℝ) ^ 2 - 2 * k + 5) with hs
  have h1 : (k:ℝ) - 1 < s := by nlinarith
  have h2 : s < (k:ℝ) + 1 := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by ring, by nlinarith⟩

lemma jr_E (k : ℕ) (hk : 2 ≤ k) (n d w : ℕ) (h2 : 2 * d ≤ n) (hw : (w:ℝ) ≤ epsOpt k * d) :
    Eform k n d ((d + w : ℕ) : ℝ) ≤
      -((d:ℝ) * ((epsHat k - epsOpt k) * (epsOpt k * d - w) + (1 - epsOpt k) * ((n:ℝ) - 2 * d))) := by
  obtain ⟨a0, a1, ab, hs, hp⟩ := jr_eps k hk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hn : (0:ℝ) ≤ (n:ℝ) - 2 * d := by
    have : ((2 * d : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
    push_cast at this; linarith
  set a := epsOpt k
  set b := epsHat k
  have key : Eform k n d ((d + w : ℕ) : ℝ) =
      -((a * d - w) * (b * d - w)) - ((n:ℝ) - 2 * d) * (((k:ℝ) - 1) * d - w) := by
    have e1 : (a * (d:ℝ) - w) * (b * d - w) = (a * b) * (d:ℝ)^2 - (a + b) * d * w + (w:ℝ)^2 := by
      ring
    rw [e1, hp, hs]
    unfold Eform
    push_cast
    ring
  have hu : 0 ≤ a * d - w := by linarith
  have h3 : (b - a) * d ≤ b * d - w := by nlinarith
  have h4 : (1 - a) * d ≤ ((k:ℝ) - 1) * d - w := by
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (k:ℝ) - 1 by linarith) hd]
  have m1 := mul_le_mul_of_nonneg_left h3 hu
  have m2 := mul_le_mul_of_nonneg_left h4 hn
  rw [key]
  nlinarith

lemma jr_fail_nonneg (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n : ℕ) (ε : ℝ) :
    0 ≤ failProb F k n ε :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma jr_fail_le (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n : ℕ) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    failProb F k n ε ≤ ∑ d ∈ Icc 1 (n / 2), ∑ w ∈ range (⌊ε * d⌋₊ + 1),
      mean F k n (fun T => (numSubreps F T d (d + w) : ℝ)) := by
  classical
  have hcount : ∀ T : Fin k → Matrix (Fin n) (Fin n) F, ¬ IsExpander F T ε →
      (1:ℝ) ≤ ∑ d ∈ Icc 1 (n / 2), ∑ w ∈ range (⌊ε * d⌋₊ + 1),
        (numSubreps F T d (d + w) : ℝ) := by
    intro T hT
    unfold IsExpander at hT
    push Not at hT
    obtain ⟨U, hU, hlt⟩ := hT
    set W := expandSpan F T U with hW
    have hUW : U ≤ W := le_sup_left
    have hde : finrank F U ≤ finrank F W := Submodule.finrank_mono hUW
    have hd1 : 1 ≤ finrank F U := by
      by_contra h
      have h0 : finrank F U = 0 := by omega
      rw [h0] at hlt
      simp only [Nat.cast_zero, mul_zero] at hlt
      exact absurd hlt (not_lt.mpr (Nat.cast_nonneg _))
    have hw : finrank F W - finrank F U ≤ ⌊ε * (finrank F U : ℝ)⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub hde]
      linarith
    have hsub : IsSubrep F T U W :=
      ⟨hUW, fun i => le_sup_of_le_right (le_iSup (fun i => U.map (Matrix.toLin' (T i))) i)⟩
    have hpos : 0 < numSubreps F T (finrank F U)
        (finrank F U + (finrank F W - finrank F U)) := by
      unfold numSubreps
      have : Nonempty {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
          finrank F p.1 = finrank F U ∧
          finrank F p.2 = finrank F U + (finrank F W - finrank F U) ∧ IsSubrep F T p.1 p.2} :=
        ⟨⟨(U, W), rfl, by change finrank F W = _; omega, hsub⟩⟩
      exact Nat.card_pos
    have h1 : (1:ℝ) ≤ (numSubreps F T (finrank F U)
        (finrank F U + (finrank F W - finrank F U)) : ℝ) := by
      exact_mod_cast hpos
    refine le_trans h1 ?_
    have hdm : finrank F U ∈ Icc 1 (n / 2) := mem_Icc.mpr ⟨hd1, by omega⟩
    have hwm : finrank F W - finrank F U ∈ range (⌊ε * (finrank F U : ℝ)⌋₊ + 1) :=
      mem_range.mpr (by omega)
    refine le_trans ?_ (single_le_sum (f := fun d : ℕ => ∑ w ∈ range (⌊ε * d⌋₊ + 1),
        (numSubreps F T d (d + w) : ℝ))
      (fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _) hdm)
    exact single_le_sum (f := fun w => (numSubreps F T (finrank F U) (finrank F U + w) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hwm
  unfold failProb mean
  simp only [← Finset.sum_div]
  rw [Nat.card_eq_fintype_card (α := Fin k → Matrix (Fin n) (Fin n) F)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hswap : (∑ d ∈ Icc 1 (n / 2), ∑ w ∈ range (⌊ε * d⌋₊ + 1),
        ∑ T : Fin k → Matrix (Fin n) (Fin n) F, (numSubreps F T d (d + w) : ℝ)) =
      ∑ T : Fin k → Matrix (Fin n) (Fin n) F,
        ∑ d ∈ Icc 1 (n / 2), ∑ w ∈ range (⌊ε * d⌋₊ + 1), (numSubreps F T d (d + w) : ℝ) := by
    rw [sum_comm (s := (univ : Finset (Fin k → Matrix (Fin n) (Fin n) F)))]
    exact sum_congr rfl fun d _ => sum_comm
  rw [hswap, Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole]
  refine sum_le_sum fun T _ => ?_
  by_cases h : IsExpander F T ε
  · rw [if_neg (not_not.mpr h)]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  · rw [if_pos h]
    exact hcount T h

theorem solution (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (hk : 2 ≤ k)
    (η : ℝ) (hη : 0 < η) :
    Filter.Tendsto (fun n => failProb F k n (epsOpt k - η)) Filter.atTop (nhds 0) := by
  obtain ⟨a0, a1, ab, hs, hp⟩ := jr_eps k hk
  set ε := epsOpt k - η with hε
  by_cases hε0 : ε ≤ 0
  · have h0 : ∀ n, failProb F k n ε = 0 := by
      intro n
      have : IsEmpty {T : Fin k → Matrix (Fin n) (Fin n) F // ¬ IsExpander F T ε} := by
        refine ⟨fun T => T.2 fun U _ => ?_⟩
        have h1 : (finrank F U : ℝ) ≤ (finrank F (expandSpan F T.1 U) : ℝ) := by
          exact_mod_cast Submodule.finrank_mono (show U ≤ expandSpan F T.1 U from le_sup_left)
        have h2 : (1 + ε) * (finrank F U : ℝ) ≤ 1 * (finrank F U : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        linarith
      unfold failProb
      simp
    simp only [h0]
    exact tendsto_const_nhds
  · push Not at hε0
    have hε1 : ε < 1 := by linarith
    have hq := jr_two_le F
    set q : ℝ := (Fintype.card F : ℝ) with hqdef
    have hq0 : 0 < q := by linarith
    set c : ℝ := min (1 - epsOpt k) ((epsHat k - epsOpt k) * η / 2) with hc
    have hc0 : 0 < c := lt_min (by linarith) (by
      have := mul_pos (show 0 < epsHat k - epsOpt k by linarith) hη
      linarith)
    set r : ℝ := q ^ (-c) with hr
    have hr0 : 0 ≤ r := Real.rpow_nonneg hq0.le _
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    set C : ℝ := Cq q ^ 2 with hC
    have hC0 : 0 ≤ C := sq_nonneg _
    have hbound : ∀ n, failProb F k n ε ≤ C * (((n:ℝ) + 1) ^ 2 * r ^ n) := by
      intro n
      refine le_trans (jr_fail_le F k n ε hε0 hε1) ?_
      have hterm : ∀ d ∈ Icc 1 (n / 2), ∀ w ∈ range (⌊ε * d⌋₊ + 1),
          mean F k n (fun T => (numSubreps F T d (d + w) : ℝ)) ≤ C * r ^ n := by
        intro d hd w hw
        obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
        have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
        have hwε : (w:ℝ) ≤ ε * d := by
          have h1 : (w:ℝ) ≤ (⌊ε * d⌋₊ : ℝ) := by
            exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hw)
          exact le_trans h1 (Nat.floor_le (mul_nonneg hε0.le hd0))
        have hwa : (w:ℝ) ≤ epsOpt k * d :=
          le_trans hwε (mul_le_mul_of_nonneg_right (by linarith) hd0)
        have hwd : w ≤ d := by
          have : (w:ℝ) ≤ d := le_trans hwε (mul_le_of_le_one_left hd0 hε1.le)
          exact_mod_cast this
        have h1 := (jr_l31 F k).1 n d (d + w) (by omega) (by omega)
        rw [← hqdef] at h1
        refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hC0)
        have hrn : r ^ n = q ^ (-c * (n:ℝ)) := by
          rw [hr, Real.rpow_mul_natCast hq0.le]
        rw [hrn]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        refine le_trans (jr_E k hk n d w (by omega) hwa) ?_
        have hn2 : (0:ℝ) ≤ (n:ℝ) - 2 * d := by
          have : ((2 * d : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * d ≤ n by omega)
          push_cast at this; linarith
        have hu : η * d ≤ epsOpt k * d - w := by
          have : ε * d = epsOpt k * d - η * d := by rw [hε]; ring
          linarith
        have c1 : c ≤ 1 - epsOpt k := min_le_left _ _
        have c2 : 2 * c ≤ (epsHat k - epsOpt k) * η := by
          have : c ≤ (epsHat k - epsOpt k) * η / 2 := min_le_right _ _
          linarith
        have m1 : c * ((n:ℝ) - 2 * d) ≤ (1 - epsOpt k) * ((n:ℝ) - 2 * d) :=
          mul_le_mul_of_nonneg_right c1 hn2
        have m2 : 2 * c * d ≤ (epsHat k - epsOpt k) * (epsOpt k * d - w) := by
          refine le_trans (mul_le_mul_of_nonneg_right c2 hd0) ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hu (by linarith)
        have m3 : c * (n:ℝ) ≤ (epsHat k - epsOpt k) * (epsOpt k * d - w) +
            (1 - epsOpt k) * ((n:ℝ) - 2 * d) := by
          have : c * (n:ℝ) = c * ((n:ℝ) - 2 * d) + 2 * c * d := by ring
          linarith
        have hd1' : (1:ℝ) ≤ d := by exact_mod_cast hd1
        have m4 := le_mul_of_one_le_left (le_trans (mul_nonneg hc0.le (Nat.cast_nonneg n)) m3) hd1'
        linarith
      have hX : 0 ≤ C * r ^ n := mul_nonneg hC0 (pow_nonneg hr0 _)
      have hin : ∀ d ∈ Icc 1 (n / 2),
          (∑ w ∈ range (⌊ε * d⌋₊ + 1), mean F k n (fun T => (numSubreps F T d (d + w) : ℝ)))
            ≤ ((n:ℝ) + 1) * (C * r ^ n) := by
        intro d hd
        obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
        refine le_trans (sum_le_card_nsmul _ _ _ (hterm d hd)) ?_
        rw [card_range, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hX
        have hfl : ⌊ε * (d:ℝ)⌋₊ ≤ n := by
          refine Nat.floor_le_of_le ?_
          refine le_trans (mul_le_of_le_one_left (Nat.cast_nonneg d) hε1.le) ?_
          exact_mod_cast (show d ≤ n by omega)
        exact_mod_cast Nat.succ_le_succ hfl
      refine le_trans (sum_le_card_nsmul _ _ _ hin) ?_
      rw [Nat.card_Icc, nsmul_eq_mul]
      have h3 : ((n / 2 + 1 - 1 : ℕ) : ℝ) ≤ (n:ℝ) + 1 := by
        exact_mod_cast (show n / 2 + 1 - 1 ≤ n + 1 by omega)
      refine le_trans (mul_le_mul_of_nonneg_right h3
        (mul_nonneg (by positivity) hX)) (le_of_eq (by ring))
    have hlim : Filter.Tendsto (fun n : ℕ => C * (((n:ℝ) + 1) ^ 2 * r ^ n)) Filter.atTop (nhds 0) := by
      have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0 hr1
      have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
      have h := ((h2.add (h1.const_mul 2)).add h0).const_mul C
      simp only [mul_zero, add_zero] at h
      refine h.congr fun n => ?_
      ring
    exact squeeze_zero (fun n => jr_fail_nonneg F k n ε) hbound hlim
