-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Claimed50.P03.lemma5_optimizedSlice
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T11:38:15.33065+00:00
-- url     : https://prove2.me/submissions/37d4d625-e1e7-419e-9592-af0843e3128f

import Definitions.hex_e0.hex_ad.Def_QAlgorithms_Papers_Independent_Claimed50_P03
noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Claimed50.P03

open MeasureTheory

attribute [local instance] Classical.propDecidable

open scoped BigOperators ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator

attribute [local instance] QAlgorithms.Papers.Independent.Claimed50.P03.namedWireMatrixMeasurableSpace

attribute [local instance] QAlgorithms.Papers.Independent.Claimed50.P03.namedWireMatrixBorelSpace

-- The word-level sign extraction is adapted from the verified proof of
-- Corollary 7 (806e87a2-6a42-42b5-a68c-b6643e17006c).
namespace SliceEstimates

private lemma g58a_nwt_mul {I : Type*} [Fintype I] [DecidableEq I] (A B : I → Matrix Bool Bool ℂ) :
    namedWireTensor A * namedWireTensor B = namedWireTensor (fun i => A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, namedWireTensor]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

private lemma g58a_nwt_trace {I : Type*} [Fintype I] [DecidableEq I] (A : I → Matrix Bool Bool ℂ) :
    (namedWireTensor A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, namedWireTensor]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

private lemma g58a_trP (p : Fin 4) : (singlePauli p).trace = if p = 0 then 2 else 0 := by
  fin_cases p <;> simp [singlePauli, pauliX, pauliY, pauliZ, Matrix.trace, Fintype.sum_bool] <;> norm_num

private lemma g58a_signsum (m : ℕ) : ∑ b : Bool, ((rademacherValue b : ℝ) : ℂ) ^ m =
    if Even m then 2 else 0 := by
  simp only [Fintype.sum_bool, rademacherValue, if_true, Bool.false_eq_true, if_false]
  split_ifs with h
  · rw [Complex.ofReal_neg, Complex.ofReal_one, h.neg_one_pow]; norm_num
  · rw [Complex.ofReal_neg, Complex.ofReal_one, (Nat.not_even_iff_odd.mp h).neg_one_pow]; norm_num

private lemma g58a_count {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (hc : Fintype.card α = Fintype.card β)
    (F : α → β) : (∀ b, Odd (Finset.univ.filter fun a => F a = b).card) ↔ Function.Bijective F := by
  constructor
  · intro h
    have hs : Function.Surjective F := by
      intro b
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (h b).pos
      exact ⟨a, (Finset.mem_filter.mp ha).2⟩
    exact (Fintype.bijective_iff_surjective_and_card F).mpr ⟨hs, hc⟩
  · intro hb b
    obtain ⟨a, rfl⟩ := hb.2 b
    have : (Finset.univ.filter fun a' => F a' = F a) = {a} := by
      ext a'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hb.1 h, fun h => h ▸ rfl⟩
    rw [this, Finset.card_singleton]; exact odd_one

private lemma g58a_sign_orth {k : ℕ} {α : Type*} [Fintype α] (hc : Fintype.card α = k) (F : α → Fin k) :
    ∑ σ : Fin k → Bool, (∏ s, ((rademacherValue (σ s) : ℝ) : ℂ)) *
      ∏ a, ((rademacherValue (σ (F a)) : ℝ) : ℂ) =
      if Function.Bijective F then (2 : ℂ) ^ k else 0 := by
  classical
  have h1 : ∀ σ : Fin k → Bool, (∏ s, ((rademacherValue (σ s) : ℝ) : ℂ)) *
      ∏ a, ((rademacherValue (σ (F a)) : ℝ) : ℂ) =
      ∏ s, ((rademacherValue (σ s) : ℝ) : ℂ) ^ ((Finset.univ.filter fun a => F a = s).card + 1) := by
    intro σ
    rw [← Finset.prod_fiberwise Finset.univ F (fun a => ((rademacherValue (σ (F a)) : ℝ) : ℂ)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [Finset.prod_congr rfl (g := fun _ => ((rademacherValue (σ s) : ℝ) : ℂ))
      (fun a ha => by rw [(Finset.mem_filter.mp ha).2]), Finset.prod_const, pow_succ]
    ring
  simp only [h1]
  have hp := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Bool))
    (fun s b => ((rademacherValue b : ℝ) : ℂ) ^ ((Finset.univ.filter fun a => F a = s).card + 1))
  rw [Fintype.piFinset_univ] at hp
  rw [← hp]
  simp only [g58a_signsum]
  have hcount := g58a_count (by simpa using hc) F
  by_cases hb : Function.Bijective F
  · have h := hcount.mpr hb
    rw [if_pos hb, Finset.prod_congr rfl (g := fun _ => (2 : ℂ)) (fun s _ => by
      rw [if_pos (by rw [Nat.even_add_one, Nat.not_even_iff_odd]; exact h s)])]
    simp
  · rw [if_neg hb]
    have h : ¬ ∀ s, Odd (Finset.univ.filter fun a => F a = s).card := fun h => hb (hcount.mp h)
    push Not at h
    obtain ⟨s, hs⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    rw [if_neg]
    rw [Nat.even_add_one, not_not]
    exact Nat.not_odd_iff_even.mp hs

private lemma g58a_path_wire (p : Fin 4) {k : ℕ} (c : ℂ) (rs : Fin k → ℝ) (ρ : Fin k → Matrix Bool Bool ℂ)
    (htr : ∀ s, (ρ s).trace = 1) :
    (singlePauli p * ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ) + (c : ℂ) • ∑ s, (rs s : ℂ) •
      (ρ s - (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)))).trace =
      if p = 0 then 1 else (c : ℂ) * ∑ s, (rs s : ℂ) * (singlePauli p * ρ s).trace := by
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sum, Matrix.mul_sub, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_sub, g58a_trP, smul_eq_mul]
  split_ifs with h
  · subst h
    simp only [singlePauli, if_true, Matrix.one_mul, htr]
    norm_num
  · simp

private lemma g58a_lhs {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} (P : I → Fin 4) (rho : Fin k → I → Matrix Bool Bool ℂ)
    (htr : ∀ s i, (rho s i).trace = 1) (e : Fin k → I) :
    (namedWireTensor (fun si : Fin k × I => if e si.1 = si.2 then singlePauli (P si.2) else 1) *
      namedWireTensor (fun si : Fin k × I => rho si.1 si.2)).trace =
      ∏ s, (singlePauli (P (e s)) * rho s (e s)).trace := by
  rw [g58a_nwt_mul, g58a_nwt_trace, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun s _ => ?_
  have : ∀ i, ((if e s = i then singlePauli (P i) else 1) * rho s i).trace =
      if e s = i then (singlePauli (P i) * rho s i).trace else 1 := by
    intro i; split_ifs <;> simp [htr]
  simp only [this]
  rw [Finset.prod_ite_eq]; simp

private lemma g58a_rhs {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} (P : I → Fin 4) (hw : pauliWeight P = k)
    (rho : Fin k → I → Matrix Bool Bool ℂ) (htr : ∀ s i, (rho s i).trace = 1) (t : ℝ)
    (σ : Fin k → Bool) :
    (wordMatrix P * productPath t rho σ).trace =
      ((t : ℂ) / ((k : ℝ) : ℂ)) ^ k * ∑ F : (wordSupport P) → Fin k,
        ∏ x : (wordSupport P), ((rademacherValue (σ (F x)) : ℝ) : ℂ) *
          (singlePauli (P x) * rho (F x) x).trace := by
  unfold wordMatrix productPath
  rw [g58a_nwt_mul, g58a_nwt_trace]
  rw [Finset.prod_congr rfl (fun i _ => g58a_path_wire (P i) ((t : ℂ) / ((k : ℝ) : ℂ)) (fun s => rademacherValue (σ s)) (fun s => rho s i) (fun s => htr s i))]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
  have hs : (Finset.univ.filter fun i => ¬ P i = 0) = wordSupport P := rfl
  rw [hs, ← Finset.prod_coe_sort, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe]
  have hk : (wordSupport P).card = k := hw
  rw [hk]
  congr 1
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

private lemma g58a_reindex {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} (P : I → Fin 4)
    (B : Fin k → I → ℂ) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin k → I =>
        Function.Injective e ∧ Finset.univ.image e = wordSupport P), ∏ s, B s (e s) =
      ∑ F ∈ Finset.univ.filter (fun F : (wordSupport P) → Fin k => Function.Bijective F),
        ∏ x : (wordSupport P), B (F x) x := by
  classical
  have memS : ∀ e : Fin k → I, Finset.univ.image e = wordSupport P → ∀ s, e s ∈ wordSupport P :=
    fun e he s => he ▸ Finset.mem_image_of_mem e (Finset.mem_univ s)
  have h1 : ∑ e ∈ Finset.univ.filter (fun e : Fin k → I =>
        Function.Injective e ∧ Finset.univ.image e = wordSupport P), ∏ s, B s (e s) =
      ∑ E : Fin k ≃ (wordSupport P), ∏ s, B s (E s).1 := by
    refine Finset.sum_bij' (fun e he => Equiv.ofBijective (fun s => (⟨e s, memS e
        (Finset.mem_filter.mp he).2.2 s⟩ : wordSupport P)) ⟨fun a b hab => (Finset.mem_filter.mp he).2.1
          (congrArg Subtype.val hab), fun x => by
            have hx : x.1 ∈ Finset.univ.image e := by
              rw [(Finset.mem_filter.mp he).2.2]; exact x.2
            obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hx
            exact ⟨s, Subtype.ext hs⟩⟩)
      (fun E _ => fun s => (E s).1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
    · intro E _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun a b hab => E.injective (Subtype.ext hab), ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, rfl⟩; exact (E s).2
      · intro hx; exact ⟨E.symm ⟨x, hx⟩, by simp⟩
    · intro e he; rfl
    · intro E _; ext s; rfl
    · intro e he; rfl
  have h2 : ∑ F ∈ Finset.univ.filter (fun F : (wordSupport P) → Fin k => Function.Bijective F),
        ∏ x : (wordSupport P), B (F x) x =
      ∑ E : (wordSupport P) ≃ Fin k, ∏ x : (wordSupport P), B (E x) x := by
    refine Finset.sum_bij' (fun F hF => Equiv.ofBijective F (Finset.mem_filter.mp hF).2)
      (fun E _ => ⇑E) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
    · intro E _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact E.bijective
    · intro F _; rfl
    · intro E _; ext x; rfl
    · intro F _; rfl
  rw [h1, h2]
  refine Finset.sum_bij' (fun E _ => E.symm) (fun E _ => E.symm) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _) (fun E _ => E.symm_symm) (fun E _ => E.symm_symm) ?_
  intro E _
  exact Fintype.prod_equiv E _ _ (fun s => by simp)

private lemma g58a_pp (a b : Fin 4) : (singlePauli a * singlePauli b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [singlePauli, pauliX, pauliY, pauliZ, Matrix.trace, Fintype.sum_bool, Matrix.mul_apply] <;>
    norm_num [Complex.I_sq]

private def assignments {I : Type*} [Fintype I] [DecidableEq I] (P : I → Fin 4) (m : ℕ) :
    Finset (Fin m → I) :=
  Finset.univ.filter fun e => Function.Injective e ∧ Finset.univ.image e = wordSupport P

private def assignmentTrace {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (P : I → Fin 4) (rho : Fin m → I → Matrix Bool Bool ℂ) : ℂ :=
  ∑ e ∈ assignments P m, ∏ s, (singlePauli (P (e s)) * rho s (e s)).trace

private def signedTrace {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (O : Matrix (I → Bool) (I → Bool) ℂ) (rho : Fin m → I → Matrix Bool Bool ℂ) (t : ℝ) : ℂ :=
  (∑ σ : Fin m → Bool, (∏ s, (rademacherValue (σ s) : ℂ)) *
    (O * productPath t rho σ).trace) / (2 : ℂ) ^ m

private lemma signedTrace_word_core {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} (P : I → Fin 4) (hw : pauliWeight P = k)
    (rho : Fin k → I → Matrix Bool Bool ℂ) (htr : ∀ s i, (rho s i).trace = 1) (t : ℝ) :
    (t : ℂ) ^ k * assignmentTrace P rho = (k : ℂ) ^ k * signedTrace (wordMatrix P) rho t := by
  classical
  unfold signedTrace assignmentTrace assignments
  set B : Fin k → I → ℂ := fun s i => (singlePauli (P i) * rho s i).trace with hB
  have hre := g58a_reindex P B
  simp only [hB] at hre
  rw [hre]
  simp only [g58a_rhs P hw rho htr t]
  have hcard : Fintype.card (wordSupport P) = k := by rw [Fintype.card_coe]; exact hw
  have e1 : ∑ σ : Fin k → Bool, (∏ s, ((rademacherValue (σ s) : ℝ) : ℂ)) *
      (((t : ℂ) / ((k : ℝ) : ℂ)) ^ k * ∑ F : (wordSupport P) → Fin k,
        ∏ x : (wordSupport P), ((rademacherValue (σ (F x)) : ℝ) : ℂ) * B (F x) x) =
      ((t : ℂ) / ((k : ℝ) : ℂ)) ^ k * ∑ F : (wordSupport P) → Fin k, (∏ x : (wordSupport P), B (F x) x) *
        ∑ σ : Fin k → Bool, (∏ s, ((rademacherValue (σ s) : ℝ) : ℂ)) *
          ∏ x : (wordSupport P), ((rademacherValue (σ (F x)) : ℝ) : ℂ) := by
    simp only [Finset.prod_mul_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun σ _ => by ring
  simp only [hB] at e1
  rw [e1]
  simp only [g58a_sign_orth hcard, mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  have : ((k : ℝ) : ℂ) = (k : ℂ) := by push_cast; rfl
  rw [this, div_pow]
  have hkk : (k : ℂ) ^ k ≠ 0 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · exact pow_ne_zero _ (by exact_mod_cast h.ne')
  field_simp

private lemma signedTrace_word {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (P : I → Fin 4) (hw : pauliWeight P = m) (rho : Fin m → I → Matrix Bool Bool ℂ)
    (htr : ∀ s i, (rho s i).trace = 1) :
    (m : ℂ) ^ m * signedTrace (wordMatrix P) rho 1 = assignmentTrace P rho := by
  have h := signedTrace_word_core P hw rho htr 1
  rw [Complex.ofReal_one, one_pow, one_mul] at h
  exact h.symm

private lemma signedTrace_sum {I L : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (S : Finset L) (P : L → I → Fin 4) (a : L → ℂ)
    (hw : ∀ l ∈ S, pauliWeight (P l) = m) (rho : Fin m → I → Matrix Bool Bool ℂ)
    (htr : ∀ s i, (rho s i).trace = 1) :
    (m : ℂ) ^ m * signedTrace (∑ l ∈ S, a l • wordMatrix (P l)) rho 1 =
      ∑ l ∈ S, a l * assignmentTrace (P l) rho := by
  have hlin : signedTrace (∑ l ∈ S, a l • wordMatrix (P l)) rho 1 =
      ∑ l ∈ S, a l * signedTrace (wordMatrix (P l)) rho 1 := by
    unfold signedTrace
    simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_div_assoc, Finset.mul_sum]
    refine congrArg (fun z : ℂ => z / (2 : ℂ) ^ m) (Finset.sum_congr rfl fun σ _ => ?_)
    ring
  rw [hlin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [← signedTrace_word (P l) (hw l hl) rho htr]
  ring

private lemma signedTrace_re {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (O : Matrix (I → Bool) (I → Bool) ℂ) (rho : Fin m → I → Matrix Bool Bool ℂ) :
    (signedTrace O rho 1).re = signAverage m (fun σ =>
      (∏ s, rademacherValue (σ s)) * effectProb O (productPath 1 rho σ)) := by
  unfold signedTrace signAverage effectProb
  rw [show (2 : ℂ) ^ m = (((2 : ℝ) ^ m : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re,
    Complex.re_sum]
  simp only [← Complex.ofReal_prod, Complex.re_ofReal_mul]

private abbrev OtherWires {I : Type*} (i : I) := {j : I // j ≠ i}

private lemma restrictWord_weight {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (P : I → Fin 4) (i : I) (hw : pauliWeight P = m + 1) (hi : P i ≠ 0) :
    pauliWeight (fun j : OtherWires i => P j.val) = m := by
  have hs : (wordSupport (fun j : OtherWires i => P j.val)).map
      (Function.Embedding.subtype _) = (wordSupport P).erase i := by
    ext x
    simp only [Finset.mem_map, wordSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.2, hj⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x, hx⟩, hx', rfl⟩
  have hc := congrArg Finset.card hs
  rw [Finset.card_map, Finset.card_erase_of_mem (by simp [wordSupport, hi])] at hc
  dsimp only [pauliWeight] at hw ⊢
  omega

private lemma assignmentTrace_last {I : Type*} [Fintype I] [DecidableEq I] (P : I → Fin 4) {q : ℕ}
    (rho : Fin (q + 1) → I → Matrix Bool Bool ℂ) :
    assignmentTrace P rho = ∑ i ∈ wordSupport P,
      (singlePauli (P i) * rho (Fin.last q) i).trace *
      assignmentTrace (fun j : OtherWires i => P j.val) (fun s j => rho s.castSucc j.val) := by
  classical
  unfold assignmentTrace
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma']
  let T (i : I) := assignments (fun j : OtherWires i => P j.val) q
  let embed (e : Σ i : I, Fin q → OtherWires i) : Fin (q + 1) → I := Fin.lastCases e.1 (fun s => (e.2 s).val)
  refine (Finset.sum_bij (s := (wordSupport P).sigma T) (t := assignments P (q + 1))
    (fun e _ => embed e) ?_ ?_ ?_ ?_).symm
  · intro e he
    rcases Finset.mem_sigma.mp he with ⟨hmem, hf⟩
    rcases (Finset.mem_filter.mp hf).2 with ⟨hinj, himg⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro a b hab
      cases a using Fin.lastCases <;> cases b using Fin.lastCases
      · rfl
      · simp [embed] at hab
        exact ((e.2 _).property hab.symm).elim
      · simp [embed] at hab
        exact ((e.2 _).property hab).elim
      · simp [embed] at hab
        exact congrArg Fin.castSucc (hinj (Subtype.ext hab))
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        cases a using Fin.lastCases with
        | last => simpa [embed] using hmem
        | cast s =>
          have hx := Finset.mem_image_of_mem e.2 (Finset.mem_univ s)
          rw [himg] at hx
          simpa [embed, wordSupport] using hx
      · intro hx
        by_cases hxi : x = e.1
        · exact ⟨Fin.last q, by simpa [embed] using hxi.symm⟩
        · have hx' : (⟨x, hxi⟩ : OtherWires e.1) ∈ Finset.univ.image e.2 := by
            rw [himg]
            simpa [wordSupport] using hx
          obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hx'
          exact ⟨s.castSucc, by simpa [embed] using congrArg Subtype.val hs⟩
  · intro e _ f _ hef
    have hi : e.1 = f.1 := by simpa [embed] using congrFun hef (Fin.last q)
    cases e with | mk i a =>
      cases f with | mk j b =>
        dsimp only at hi
        subst j
        congr 1
        ext s
        simpa [embed] using congrFun hef s.castSucc
  · intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨hinj, himg⟩
    let i := e (Fin.last q)
    let f (s : Fin q) : OtherWires i := ⟨e s.castSucc, fun h => Fin.castSucc_ne_last s (hinj h)⟩
    refine ⟨⟨i, f⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [← himg]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro a b h
        exact Fin.castSucc_injective _ (hinj (congrArg Subtype.val h))
      · ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩
          have hx := Finset.mem_image_of_mem e (Finset.mem_univ a.castSucc)
          rw [himg] at hx
          simpa [wordSupport, f] using hx
        · intro hx
          have hx' : x.val ∈ Finset.univ.image e := by
            rw [himg]
            simpa [wordSupport] using hx
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx'
          cases a using Fin.lastCases
          · exact (x.property ha.symm).elim
          · exact ⟨_, Subtype.ext ha⟩
    · funext s
      cases s using Fin.lastCases <;> simp [embed, i, f]
  · intro e _
    rw [Fin.prod_univ_castSucc]
    simp only [embed, Fin.lastCases_last, Fin.lastCases_castSucc]
    ac_rfl


private def pauliAxis (p : Fin 3) : Fin 4 := ⟨p.val + 1, by omega⟩

private def clipZ (u : ℝ × ℝ) : ℝ := max (-1) (min 1 u.1)

private def blochRadius (u : ℝ × ℝ) : ℝ := Real.sqrt (1 - clipZ u ^ 2)

private def blochCoord (u : ℝ × ℝ) (p : Fin 3) : ℝ :=
  ![blochRadius u * Real.cos u.2, blochRadius u * Real.sin u.2, clipZ u] p

private lemma clipZ_bounds (u : ℝ × ℝ) : -1 ≤ clipZ u ∧ clipZ u ≤ 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clipZ_eq (u : ℝ × ℝ) (h : u.1 ∈ Set.Icc (-1 : ℝ) 1) : clipZ u = u.1 := by
  simp [clipZ, min_eq_right h.2, max_eq_right h.1]

private lemma haarQubit_00 (u : ℝ × ℝ) :
    (haarQubit u) false false = (((1 + clipZ u) / 2 : ℝ) : ℂ) := by
  let a := Real.sqrt ((1 + clipZ u) / 2)
  change (a : ℂ) * conj (a : ℂ) = _
  have ha : 0 ≤ (1 + clipZ u) / 2 := by linarith [(clipZ_bounds u).1]
  rw [Complex.mul_conj, Complex.normSq_ofReal]
  congr 1
  simpa only [pow_two] using Real.sq_sqrt ha

private lemma haarQubit_11 (u : ℝ × ℝ) :
    (haarQubit u) true true = (((1 - clipZ u) / 2 : ℝ) : ℂ) := by
  let a := Real.sqrt ((1 - clipZ u) / 2)
  let e := Complex.exp (Complex.I * (u.2 : ℂ))
  change (a * e) * conj (a * e) = _
  have ha : 0 ≤ (1 - clipZ u) / 2 := by linarith [(clipZ_bounds u).2]
  have he : Complex.normSq e = 1 := by
    dsimp [e]
    rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [Complex.mul_conj, Complex.normSq_mul, Complex.normSq_ofReal, he, mul_one]
  congr 1
  simpa only [pow_two] using Real.sq_sqrt ha

private lemma haarQubit_trace (u : ℝ × ℝ) : (haarQubit u).trace = 1 := by
  rw [Matrix.trace, Fintype.sum_bool]
  change (haarQubit u) true true + (haarQubit u) false false = 1
  rw [haarQubit_00, haarQubit_11]
  push_cast
  ring

private lemma haarQubit_continuous : Continuous haarQubit := by
  unfold haarQubit pureDensity
  apply continuous_matrix fun a b => ?_
  simp only [Matrix.of_apply, PiLp.toLp_apply]
  cases a <;> cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

private lemma haarQubit_axis (u : ℝ × ℝ) (p : Fin 3) :
    (singlePauli (pauliAxis p) * haarQubit u).trace = (blochCoord u p : ℂ) := by
  have hm : 0 ≤ (1 - clipZ u) / 2 := by linarith [(clipZ_bounds u).2]
  have hp : 0 ≤ (1 + clipZ u) / 2 := by linarith [(clipZ_bounds u).1]
  have hr : blochRadius u = 2 * (Real.sqrt ((1 + clipZ u) / 2) * Real.sqrt ((1 - clipZ u) / 2)) := by
    unfold blochRadius
    rw [← Real.sqrt_mul hp, show (2 : ℝ) = Real.sqrt 4 by norm_num,
      ← Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num)]
    congr 1
    ring
  have h01 : (haarQubit u) false true = (blochRadius u : ℂ) / 2 *
      ((Real.cos u.2 : ℂ) - (Real.sin u.2 : ℂ) * Complex.I) := by
    simp only [haarQubit, pureDensity, Matrix.of_apply, PiLp.toLp_apply, Bool.false_eq_true,
      if_false, if_true, map_mul, Complex.conj_ofReal, hr, clipZ]
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have h10 : (haarQubit u) true false = (blochRadius u : ℂ) / 2 *
      ((Real.cos u.2 : ℂ) + (Real.sin u.2 : ℂ) * Complex.I) := by
    simp only [haarQubit, pureDensity, Matrix.of_apply, PiLp.toLp_apply, Bool.false_eq_true,
      if_false, if_true, Complex.conj_ofReal, hr, clipZ]
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    push_cast
    ring
  fin_cases p <;> simp [pauliAxis, singlePauli, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.mul_apply,
    haarQubit_00, haarQubit_11, h01, h10, blochCoord] <;> push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma localMaximizer_trace (b : Fin 3 → ℝ) : (localMaximizer b).trace = 1 := by
  have htr (p : Fin 3) : (singlePauli (pauliAxis p)).trace = 0 := by
    fin_cases p <;> simp [pauliAxis, singlePauli, pauliX, pauliY, pauliZ, Matrix.trace]
  unfold localMaximizer
  dsimp only
  split_ifs
  · rw [Matrix.trace_smul, Matrix.trace_add]
    simp [pauliZ, Matrix.trace]
  · rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum]
    have he (j : Fin 3) : (singlePauli ⟨j.val + 1, by omega⟩).trace = 0 := htr j
    simp only [Matrix.trace_smul, he, smul_zero, Finset.sum_const_zero, add_zero]
    simp [Matrix.trace]

private lemma localMaximizer_field (b : Fin 3 → ℝ) :
    (∑ p, (b p : ℂ) * (singlePauli (pauliAxis p) * localMaximizer b).trace) =
      (Real.sqrt (∑ p, b p ^ 2) : ℂ) := by
  let r := Real.sqrt (∑ p, b p ^ 2)
  have hsq : r ^ 2 = ∑ p, b p ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_cases hz : r = 0
  · have h0 (p : Fin 3) : b p = 0 := by
      have hb := Finset.single_le_sum (f := fun p => b p ^ 2) (fun j _ => sq_nonneg (b j)) (Finset.mem_univ p)
      rw [← hsq, hz] at hb
      nlinarith
    change _ = (r : ℂ)
    simp [h0, hz]
  · have htr (p : Fin 3) : (singlePauli (pauliAxis p)).trace = 0 := by
      fin_cases p <;> simp [pauliAxis, singlePauli, pauliX, pauliY, pauliZ, Matrix.trace]
    have hpair (p j : Fin 3) : (singlePauli (pauliAxis p) * singlePauli (pauliAxis j)).trace =
        if p = j then 2 else 0 := by
      fin_cases p <;> fin_cases j <;>
        simp [pauliAxis, singlePauli, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.mul_apply,
          Complex.I_sq] <;> norm_num [Complex.I_sq]
    have hproj (p : Fin 3) :
        (singlePauli (pauliAxis p) * localMaximizer b).trace = ((b p / r : ℝ) : ℂ) := by
      unfold localMaximizer
      dsimp only
      rw [if_neg hz, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add,
        Matrix.mul_one, htr, zero_add, Matrix.mul_sum, Matrix.trace_sum]
      have he (j : Fin 3) : (singlePauli (pauliAxis p) * singlePauli ⟨j.val + 1, by omega⟩).trace =
          if p = j then 2 else 0 := hpair p j
      simp only [Matrix.mul_smul, Matrix.trace_smul, he, smul_eq_mul, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      push_cast
      change 1 / 2 * ((b p : ℂ) / (r : ℂ) * 2) = _
      ring
    change _ = (r : ℂ)
    rw [show (∑ p, (b p : ℂ) * (singlePauli (pauliAxis p) * localMaximizer b).trace) =
        ((∑ p, b p ^ 2 / r : ℝ) : ℂ) by
      push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hproj]
      push_cast
      ring]
    rw [← Finset.sum_div, ← hsq]
    congr 1
    field_simp


private lemma split_axis {n : ℕ} (i : Fin n) (m : ℕ) (f : (Fin n → Fin 4) → ℂ) :
    (∑ P ∈ Finset.univ.filter (fun P : Fin n → Fin 4 => pauliWeight P = m ∧ P i ≠ 0), f P) =
    ∑ p : Fin 3, ∑ P ∈ Finset.univ.filter (fun P : Fin n → Fin 4 =>
      pauliWeight P = m ∧ (P i).val = p.val + 1), f P := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
  refine Finset.sum_congr rfl fun P _ => ?_
  by_cases hw : pauliWeight P = m
  · simp only [hw, true_and]
    by_cases h0 : P i = 0
    · simp [h0]
    · rw [if_pos h0]
      have hv : 0 < (P i).val := Fin.pos_iff_ne_zero.mpr h0
      let p : Fin 3 := ⟨(P i).val - 1, by have := (P i).isLt; omega⟩
      have hp : (P i).val = p.val + 1 := by dsimp [p]; omega
      rw [Finset.sum_eq_single p, if_pos hp]
      · intro b _ hb
        refine if_neg fun he => hb (Fin.ext ?_)
        omega
      · simp
  · simp [hw]

set_option maxHeartbeats 1200000 in
private lemma full_signedTrace {n q : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ)
    (rho : Fin (q + 1) → Fin n → Matrix Bool Bool ℂ) (htr : ∀ s i, (rho s i).trace = 1) :
    ((q + 1 : ℕ) : ℂ) ^ (q + 1) * signedTrace (homogeneousSlice (q + 1) H) rho 1 =
      (q : ℂ) ^ q * ∑ i, ∑ p : Fin 3,
        (singlePauli (pauliAxis p) * rho (Fin.last q) i).trace *
          signedTrace (deletedSlice (q + 1) H i p) (fun s (j : OtherWires i) => rho s.castSucc j.val) 1 := by
  classical
  let m := q + 1
  let a (P : Fin n → Fin 4) := (coefficient H P : ℂ)
  let sub (i : Fin n) := fun (s : Fin q) (j : OtherWires i) => rho s.castSucc j.val
  let z (i : Fin n) (P : Fin n → Fin 4) :=
    assignmentTrace (fun j : OtherWires i => P j.val) (sub i)
  let L (i : Fin n) (p : Fin 4) := (singlePauli p * rho (Fin.last q) i).trace
  have deleted (i : Fin n) (p : Fin 3) : (q : ℂ) ^ q *
      signedTrace (deletedSlice m H i p) (sub i) 1 =
      ∑ P ∈ Finset.univ.filter (fun P : Fin n → Fin 4 => pauliWeight P = m ∧ (P i).val = p.val + 1),
        a P * z i P := by
    let S := Finset.univ.filter (fun P : Fin n → Fin 4 =>
      pauliWeight P = m ∧ (P i).val = p.val + 1)
    let f (P : Fin n → Fin 4) (j : OtherWires i) := P j.val
    have hw (P : Fin n → Fin 4) (hP : P ∈ S) : pauliWeight (f P) = q := by
      have hp := (Finset.mem_filter.mp hP).2
      refine restrictWord_weight P i hp.1 ?_
      intro h0
      have h := hp.2
      simp [h0] at h
    exact signedTrace_sum S f a hw (sub i) (fun s j => htr s.castSucc j.val)
  unfold homogeneousSlice
  let S := Finset.univ.filter (fun P : Fin n → Fin 4 => pauliWeight P = m)
  have hsigned := signedTrace_sum S (fun (P : Fin n → Fin 4) => P) a
    (fun P hP => (Finset.mem_filter.mp hP).2) rho htr
  change (m : ℂ) ^ m * signedTrace (∑ P ∈ S, a P • wordMatrix P) rho 1 = _
  rw [hsigned]
  simp_rw [assignmentTrace_last, Finset.mul_sum]
  have hs : ∑ P ∈ Finset.univ.filter (fun P : Fin n → Fin 4 => pauliWeight P = m),
      ∑ i ∈ wordSupport P, a P * (L i (P i) * z i P) =
      ∑ i : Fin n, ∑ P ∈ Finset.univ.filter
        (fun P : Fin n → Fin 4 => pauliWeight P = m ∧ P i ≠ 0), a P * (L i (P i) * z i P) := by
    simp only [wordSupport, Finset.sum_filter]
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    by_cases h : pauliWeight P = m <;> simp [h]
  change (∑ P ∈ Finset.univ.filter (fun P : Fin n → Fin 4 => pauliWeight P = m),
      ∑ i ∈ wordSupport P, a P * (L i (P i) * z i P)) = _
  rw [hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [split_axis i m (fun P => a P * (L i (P i) * z i P))]
  refine Finset.sum_congr rfl fun p _ => ?_
  change _ = (q : ℂ) ^ q * (L i (pauliAxis p) * signedTrace (deletedSlice m H i p) (sub i) 1)
  rw [mul_left_comm, deleted, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  have haxis : P i = pauliAxis p := Fin.ext (Finset.mem_filter.mp hP).2.2
  rw [haxis]
  ring

private lemma completed_signedTrace {n q : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ)
    (rho : Fin q → Fin n → Matrix Bool Bool ℂ) (htr : ∀ s i, (rho s i).trace = 1) :
    ((q + 1 : ℕ) : ℝ) ^ (q + 1) *
      (signedTrace (homogeneousSlice (q + 1) H) (completedReplicas H rho) 1).re =
        (q : ℝ) ^ q * ∑ i, Real.sqrt (∑ p, localBeta H rho i p ^ 2) := by
  classical
  have hlast (i : Fin n) : completedReplicas H rho (Fin.last q) i =
      localMaximizer (localBeta H rho i) := by simp [completedReplicas]
  have hinit (s : Fin q) (i : Fin n) : completedReplicas H rho s.castSucc i = rho s i := by
    simp [completedReplicas, s.isLt]
  have hcomp (s : Fin (q + 1)) (i : Fin n) : (completedReplicas H rho s i).trace = 1 := by
    cases s using Fin.lastCases <;> simp only [hlast, hinit, localMaximizer_trace, htr]
  have h := full_signedTrace H (completedReplicas H rho) hcomp
  simp only [hlast, hinit] at h
  have key (i : Fin n) (p : Fin 3) : (singlePauli (pauliAxis p) *
      localMaximizer (localBeta H rho i)).trace.im = 0 := by
    let b := localBeta H rho i
    change (singlePauli (pauliAxis p) * localMaximizer b).trace.im = 0
    unfold localMaximizer
    dsimp only
    split_ifs with hb
    · fin_cases p <;>
        simp [pauliAxis, singlePauli, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.trace]
    · have htr (p : Fin 3) : (singlePauli (pauliAxis p)).trace = 0 := by
        fin_cases p <;> simp [pauliAxis, singlePauli, pauliX, pauliY, pauliZ, Matrix.trace]
      rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add, Matrix.mul_one,
        htr, zero_add, Matrix.mul_sum, Matrix.trace_sum]
      have he (j : Fin 3) : (singlePauli (pauliAxis p) * singlePauli ⟨j.val + 1, by omega⟩).trace =
          if pauliAxis p = pauliAxis j then 2 else 0 := g58a_pp _ _
      simp only [Matrix.mul_smul, Matrix.trace_smul, he, smul_eq_mul, Complex.mul_im,
        Complex.div_ofReal_im, Complex.ofReal_im, Complex.im_sum]
      simp [apply_ite Complex.im, Complex.div_im]
  have hre := congrArg Complex.re h
  rw [← Complex.ofReal_natCast (q + 1), ← Complex.ofReal_natCast q,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow] at hre
  simp only [Complex.re_ofReal_mul, Complex.re_sum, Complex.mul_re, key, zero_mul, sub_zero,
    Complex.ofReal_re, Complex.ofReal_im] at hre
  calc
    _ = (q : ℝ) ^ q * ∑ i, ∑ p, (singlePauli (pauliAxis p) *
        localMaximizer (localBeta H rho i)).trace.re * localBeta H rho i p := by
      simpa only [signedTrace_re, localBeta] using hre
    _ = _ := by
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfield := congrArg Complex.re (localMaximizer_field (localBeta H rho i))
      simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re] at hfield
      simpa only [mul_comm (localBeta H rho i _)] using hfield

end SliceEstimates


noncomputable section
open QAlgorithms.Papers.Independent.Claimed50.P03
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology InnerProductSpace

-- Radial projection and rotational invariance of the Bloch-coordinate law.
namespace SliceSphere

private def planar (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 * x.2, x.1 * Real.sqrt (1 - x.2 ^ 2))

private def planarDomain : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1

private def halfDisk : Set (ℝ × ℝ) := {x | 0 < x.2 ∧ x.1 ^ 2 + x.2 ^ 2 < 1}

private lemma planarDomain_measurable : MeasurableSet planarDomain :=
  measurableSet_Ioo.prod measurableSet_Ioo

private lemma radsq_pos {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - z ^ 2 := by
  have hz' : 0 < (1-z) * (1+z) := mul_pos (by linarith [hz.2]) (by linarith [hz.1])
  nlinarith

private lemma planar_sq {x : ℝ × ℝ} (hx : x ∈ planarDomain) :
    (planar x).1 ^ 2 + (planar x).2 ^ 2 = x.1 ^ 2 := by
  have hs := Real.sq_sqrt (radsq_pos hx.2).le
  unfold planar
  dsimp only
  linear_combination x.1 ^ 2 * hs

private lemma planar_image : planar '' planarDomain = halfDisk := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨mul_pos hx.1.1 (Real.sqrt_pos.2 (radsq_pos hx.2)), by
      rw [planar_sq hx]
      exact pow_lt_one₀ hx.1.1.le hx.1.2 (by decide)⟩
  · intro hy
    let r := Real.sqrt (y.1 ^ 2 + y.2 ^ 2)
    have hr : 0 < r := Real.sqrt_pos.2 (by nlinarith [sq_pos_of_pos hy.1, sq_nonneg y.1])
    have hs : r ^ 2 = y.1 ^ 2 + y.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hr1 : r < 1 := by nlinarith [hy.2]
    have hy1 : |y.1| < r := by
      have ha := sq_pos_of_pos hy.1
      nlinarith [sq_abs y.1, abs_nonneg y.1]
    let z := y.1 / r
    have hz : z ∈ Ioo (-1 : ℝ) 1 := by
      have ha : |z| < 1 := by
        dsimp [z]; rw [abs_div, abs_of_pos hr, div_lt_one hr]; exact hy1
      exact abs_lt.mp ha
    have hx : (r, z) ∈ planarDomain := ⟨⟨hr, hr1⟩, hz⟩
    refine ⟨(r,z), hx, Prod.ext ?_ ?_⟩
    · change r * (y.1 / r) = y.1
      field_simp
    · have hp := planar_sq hx
      have hfirst : (planar (r,z)).1 = y.1 := by
        change r * (y.1 / r) = y.1
        field_simp
      have hsecond : 0 < (planar (r,z)).2 := mul_pos hr (Real.sqrt_pos.2 (radsq_pos hz))
      rw [hfirst] at hp
      change y.1 ^ 2 + (planar (r,z)).2 ^ 2 = r ^ 2 at hp
      apply (pow_left_inj₀ hsecond.le hy.1.le (by decide : 2 ≠ 0)).mp
      linarith

private lemma planar_inj : InjOn planar planarDomain := by
  intro x hx y hy h
  have hx' := planar_sq hx
  have hy' := planar_sq hy
  rw [h] at hx'
  have h1 : x.1 = y.1 := by
    have hpow : x.1 ^ 2 = y.1 ^ 2 := hx'.symm.trans hy'
    exact (pow_left_inj₀ hx.1.1.le hy.1.1.le (by decide : 2 ≠ 0)).mp hpow
  refine Prod.ext h1 ?_
  have h2 : x.1 * x.2 = y.1 * y.2 := congrArg Prod.fst h
  rwa [← h1, mul_right_inj' hx.1.1.ne'] at h2

private def planarDeriv (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![x.2, x.1; Real.sqrt (1 - x.2^2), -x.1 * x.2 / Real.sqrt (1 - x.2^2)]).toContinuousLinearMap

private lemma planar_hasFDerivAt {x : ℝ × ℝ} (hx : x ∈ planarDomain) :
    HasFDerivAt planar (planarDeriv x) x := by
  have hrad := radsq_pos hx.2
  have hinner : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-(2*x.2)) x.2 := by
    have h := (hasDerivAt_const x.2 (1 : ℝ)).sub ((hasDerivAt_id x.2).pow 2)
    convert h using 1
    all_goals first | rfl | (ext z; rfl) | (simp [id] <;> ring)
  have hroot : HasDerivAt (fun z : ℝ => Real.sqrt (1 - z ^ 2))
      (-x.2 / Real.sqrt (1 - x.2 ^ 2)) x.2 := by
    convert (Real.hasDerivAt_sqrt hrad.ne').comp x.2 hinner using 1
    all_goals first | rfl | (field_simp <;> ring)
  unfold planar planarDeriv
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hf := @hasFDerivAt_fst ℝ _ ℝ _ _ ℝ _ _ x
  have hg := @hasFDerivAt_snd ℝ _ ℝ _ _ ℝ _ _ x
  convert HasFDerivAt.prodMk (𝕜 := ℝ) (hf.mul hg)
    (hf.mul (hroot.comp_hasFDerivAt x hg)) using 2 <;>
    first | rfl | simp [smul_smul, add_comm, div_eq_mul_inv, mul_comm, mul_assoc, neg_smul]
  apply ContinuousLinearMap.ext
  intro y
  simp

private lemma planar_det {x : ℝ × ℝ} (hx : x ∈ planarDomain) :
    |(planarDeriv x).det| = x.1 / Real.sqrt (1 - x.2 ^ 2) := by
  let u := Real.sqrt (1-x.2^2)
  have hu : 0 < u := Real.sqrt_pos.2 (radsq_pos hx.2)
  have hs : u^2 = 1-x.2^2 := Real.sq_sqrt (radsq_pos hx.2).le
  unfold planarDeriv
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  change |x.2 * (-x.1 * x.2 / u) - x.1 * u| = x.1 / u
  have he : x.2 * (-x.1 * x.2 / u) - x.1 * u = -(x.1 / u) := by
    field_simp
    linear_combination -x.1 * hs
  rw [he, abs_neg, abs_of_pos (div_pos hx.1.1 hu)]


private lemma lintegral_planar (f : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ x in halfDisk, ENNReal.ofReal x.2 * f x) =
      ∫⁻ x in planarDomain, ENNReal.ofReal (x.1 ^ 2) * f (planar x) := by
  rw [← planar_image, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    planarDomain_measurable (fun x hx => (planar_hasFDerivAt hx).hasFDerivWithinAt) planar_inj]
  apply setLIntegral_congr_fun planarDomain_measurable
  intro x hx
  dsimp only
  have hpos : 0 ≤ x.1 / Real.sqrt (1-x.2^2) := div_nonneg hx.1.1.le (Real.sqrt_nonneg _)
  rw [planar_det hx, ← mul_assoc, ← ENNReal.ofReal_mul hpos]
  congr 2
  change x.1 / √(1 - x.2 ^ 2) * (x.1 * √(1 - x.2 ^ 2)) = x.1 ^ 2
  field_simp [(Real.sqrt_pos.2 (radsq_pos hx.2)).ne']

abbrev Space := EuclideanSpace ℝ (Fin 3)

private def coordinates (x : ℝ × (ℝ × ℝ)) : Space := WithLp.toLp 2 ![x.2.1, x.2.2, x.1]

private def spherePoint (z a : ℝ) : Space :=
  coordinates (z, (√(1-z^2) * Real.cos a, √(1-z^2) * Real.sin a))

private def radialProj (x : Space) : Space := ‖x‖⁻¹ • x

private lemma coordinates_norm (x : ℝ × (ℝ × ℝ)) :
    ‖coordinates x‖ ^ 2 = x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  change |x.2.1| ^ 2 + |x.2.2| ^ 2 + |x.1| ^ 2 = _
  simp only [sq_abs]
  ring

private lemma coordinates_measurable : Measurable coordinates := by
  apply (PiLp.volume_preserving_toLp (Fin 3)).measurable.comp
  refine measurable_pi_lambda _ fun i => ?_
  fin_cases i
  · exact measurable_fst.comp measurable_snd
  · exact measurable_snd.comp measurable_snd
  · exact measurable_fst

private lemma spherePoint_measurable : Measurable (fun x : ℝ × ℝ => spherePoint x.1 x.2) :=
  coordinates_measurable.comp (by fun_prop)

private lemma radialProj_measurable : Measurable radialProj := by
  unfold radialProj
  fun_prop

private lemma coordinates_preserving : MeasurePreserving coordinates volume volume := by
  let e : Unit ⊕ (Unit ⊕ Unit) ≃ Fin 3 := Equiv.symm
    (⟨fun i => if i = 0 then .inr (.inl ()) else if i = 1 then .inr (.inr ()) else .inl (),
     fun u => match u with | .inl _ => 2 | .inr (.inl _) => 0 | .inr (.inr _) => 1,
     by intro i; fin_cases i <;> decide,
     by rintro (_| (_|_)) <;> rfl⟩ : Fin 3 ≃ Unit ⊕ (Unit ⊕ Unit))
  have h₁ := (measurePreserving_funUnique (volume : Measure ℝ) Unit).symm
  have h₂ := (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Unit ⊕ Unit => ℝ))
  have h₃ := volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Unit ⊕ (Unit ⊕ Unit) => ℝ)
  have h₄ := volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) e
  have hh := (PiLp.volume_preserving_toLp (Fin 3)).comp
    (h₄.comp (h₃.comp (h₁.prod ((h₂.comp (h₁.prod h₁))))))
  convert hh using 1 <;> try rfl
  funext x
  apply PiLp.ext
  intro j
  fin_cases j <;> rfl


private lemma period_angles (g : ℝ → ℝ≥0∞) (hp : Function.Periodic g (2 * π)) :
    (∫⁻ a in Ioo (-π) π, g a) = ∫⁻ a in Icc (0 : ℝ) (2 * π), g a := by
  letI : Fact (0 < 2 * π) := ⟨by positivity⟩
  rw [restrict_Ioo_eq_restrict_Ioc, ← restrict_Ioc_eq_restrict_Icc]
  have h₁ := AddCircle.lintegral_preimage (2 * π) (-π) hp.lift
  have h₂ := AddCircle.lintegral_preimage (2 * π) 0 hp.lift
  simp only [Function.Periodic.lift_coe, zero_add] at h₁ h₂
  rw [show -π + 2 * π = π by ring] at h₁
  exact h₁.trans h₂.symm

private lemma radial_on_polar {x : ℝ × ℝ} (hx : x ∈ planarDomain) (a : ℝ) :
    radialProj (coordinates ((planar x).1, polarCoord.symm ((planar x).2, a))) =
      spherePoint x.2 a := by
  let y := coordinates ((planar x).1, polarCoord.symm ((planar x).2, a))
  have hnorm : ‖y‖ ^ 2 = x.1 ^ 2 := by
    dsimp only [y]
    rw [coordinates_norm, polarCoord_symm_apply]
    have ht := Real.cos_sq_add_sin_sq a
    change (planar x).1 ^ 2 + ((planar x).2 * Real.cos a) ^ 2 +
      ((planar x).2 * Real.sin a) ^ 2 = x.1 ^ 2
    linear_combination planar_sq hx + ((planar x).2 ^ 2) * ht
  have hy : ‖y‖ = x.1 := (pow_left_inj₀ (norm_nonneg _) hx.1.1.le (by decide : 2 ≠ 0)).mp hnorm
  change ‖y‖⁻¹ • y = _
  rw [hy]
  have hr := hx.1.1.ne'
  ext i
  fin_cases i <;>
    simp [y, coordinates, planar, polarCoord_symm_apply, spherePoint, ← mul_assoc, hr]

private def ballMeasure : Measure Space := (volume : Measure Space).restrict (Metric.ball 0 1)

private lemma radial_integral (f : Space → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (radialProj x) ∂ballMeasure) =
       ENNReal.ofReal (1 / 3) *
         ∫⁻ u, f (spherePoint u.1 u.2) ∂(volume.restrict (Icc (-1 : ℝ) 1)).prod
           (volume.restrict (Icc (0 : ℝ) (2 * π))) := by
  let g (x : ℝ × (ℝ × ℝ)) := f (radialProj (coordinates x))
  let U : Set (ℝ × (ℝ × ℝ)) := coordinates ⁻¹' Metric.ball 0 1
  have hU : MeasurableSet U := coordinates_measurable measurableSet_ball
  have hg : Measurable g := hf.comp (radialProj_measurable.comp coordinates_measurable)
  have hcoord := coordinates_preserving.restrict_preimage (measurableSet_ball (x := (0 : Space)) (ε := 1))
  change (∫⁻ x, (f ∘ radialProj) x ∂volume.restrict (Metric.ball (0 : Space) 1)) = _
  rw [← hcoord.lintegral_comp (hf.comp radialProj_measurable)]
  change (∫⁻ x in U, g x ∂(volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) = _
  rw [← lintegral_indicator hU, lintegral_prod _ (hg.indicator hU).aemeasurable]
  conv_lhs =>
    arg 2
    intro z
    rw [← lintegral_comp_polarCoord_symm]
  let J : Set ℝ := Ioo (-π) π
  change (∫⁻ z : ℝ, ∫⁻ y in Ioi (0 : ℝ) ×ˢ J,
      ENNReal.ofReal y.1 * U.indicator g (z, polarCoord.symm y)) = _
  have inner (z : ℝ) : (∫⁻ y in Ioi (0 : ℝ) ×ˢ J,
      ENNReal.ofReal y.1 * U.indicator g (z, polarCoord.symm y)) =
      ∫⁻ r : ℝ, ∫⁻ a in J,
        halfDisk.indicator (fun x => ENNReal.ofReal x.2 * g (x.1, polarCoord.symm (x.2,a))) (z,r) := by
    have hm : Measurable (fun y : ℝ × ℝ =>
        ENNReal.ofReal y.1 * U.indicator g (z, polarCoord.symm y)) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul ((hg.indicator hU).comp
        (measurable_const.prodMk continuous_polarCoord_symm.measurable))
    change (∫⁻ y in Ioi (0 : ℝ) ×ˢ J, _ ∂(volume : Measure ℝ).prod volume) = _
    rw [setLIntegral_prod _ hm.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro r
    by_cases hr : 0 < r
    · have he (a : ℝ) : (z, polarCoord.symm (r,a)) ∈ U ↔ (z,r) ∈ halfDisk := by
        change coordinates (z, polarCoord.symm (r,a)) ∈ Metric.ball 0 1 ↔ 0 < r ∧ z^2 + r^2 < 1
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖coordinates (z, polarCoord.symm (r,a))‖ ^ 2 = z^2 + r^2 := by
          rw [coordinates_norm, polarCoord_symm_apply]
          change z ^ 2 + (r * Real.cos a) ^ 2 + (r * Real.sin a) ^ 2 = z^2 + r^2
          linear_combination r^2 * Real.cos_sq_add_sin_sq a
        rw [← hsq, and_iff_right hr]
        simpa using (pow_lt_pow_iff_left₀ (norm_nonneg (coordinates (z, polarCoord.symm (r,a))))
          (zero_le_one : (0 : ℝ) ≤ 1) (by decide : 2 ≠ 0)).symm
      rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
      apply lintegral_congr
      intro a
      by_cases h : (z,r) ∈ halfDisk
      · rw [indicator_of_mem h, indicator_of_mem ((he a).2 h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt (he a).1 h), mul_zero]
    · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]
      symm
      calc
        _ = ∫⁻ _ : ℝ in J, (0 : ℝ≥0∞) := lintegral_congr (fun a => indicator_of_notMem (fun h => hr h.1) _)
        _ = 0 := lintegral_zero
  simp_rw [inner]
  have hd : MeasurableSet halfDisk := by
    apply (measurableSet_lt measurable_const measurable_snd).inter
    exact measurableSet_lt (show Measurable (fun x : ℝ × ℝ => x.1 ^ 2 + x.2 ^ 2) by fun_prop) measurable_const
  let G (x : (ℝ × ℝ) × ℝ) := halfDisk.indicator
    (fun y => ENNReal.ofReal y.2 * g (y.1, polarCoord.symm (y.2, x.2))) x.1
  have hG : Measurable G := by
    have he : G = (Prod.fst ⁻¹' halfDisk).indicator
        (fun x => ENNReal.ofReal x.1.2 * g (x.1.1, polarCoord.symm (x.1.2,x.2))) := rfl
    rw [he]
    refine Measurable.indicator ?_ (measurable_fst hd)
    exact (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_fst)).mul
      (hg.comp (by fun_prop))
  change (∫⁻ z, ∫⁻ r, ∫⁻ a in J, G ((z,r),a)) = _
  rw [← lintegral_prod (fun x : ℝ × ℝ => ∫⁻ a in J, G (x,a)) hG.lintegral_prod_right'.aemeasurable]
  change (∫⁻ x : ℝ × ℝ, ∫⁻ a in J, G (x,a)) = _
  rw [lintegral_lintegral_swap hG.aemeasurable]
  simp_rw [show ∀ a, (∫⁻ x : ℝ × ℝ, G (x,a)) = ∫⁻ x in halfDisk,
      ENNReal.ofReal x.2 * g (x.1, polarCoord.symm (x.2,a)) from fun a => lintegral_indicator hd _]
  simp_rw [lintegral_planar]
  have hpolar (a : ℝ) : (∫⁻ x in planarDomain, ENNReal.ofReal (x.1 ^ 2) *
      g ((planar x).1, polarCoord.symm ((planar x).2,a))) =
      ∫⁻ x in planarDomain, ENNReal.ofReal (x.1 ^ 2) * f (spherePoint x.2 a) := by
    apply setLIntegral_congr_fun planarDomain_measurable
    intro x hx
    dsimp only [g]
    rw [radial_on_polar hx a]
  simp_rw [hpolar]
  have hpow : (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x^2)) = ENNReal.ofReal (1 / 3) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      rw [integral_pow]; norm_num
    · exact (continuous_id.pow 2).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
    · exact Filter.Eventually.of_forall (fun x => sq_nonneg x)
  have hfactor (a : ℝ) : (∫⁻ x in planarDomain, ENNReal.ofReal (x.1 ^ 2) * f (spherePoint x.2 a)) =
      (ENNReal.ofReal (1 / 3)) * ∫⁻ z in Ioo (-1 : ℝ) 1, f (spherePoint z a) := by
    have hfa : Measurable (fun z : ℝ => f (spherePoint z a)) := hf.comp
      (spherePoint_measurable.comp (measurable_id.prodMk measurable_const))
    change (∫⁻ x in Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, ENNReal.ofReal (x.1 ^ 2) *
      f (spherePoint x.2 a) ∂(volume : Measure ℝ).prod volume) = _
    rw [← Measure.prod_restrict]
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 2)) := by fun_prop
    exact (lintegral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (ν := volume.restrict (Ioo (-1 : ℝ) 1)) hm.aemeasurable hfa.aemeasurable).trans (by rw [hpow])
  simp_rw [hfactor]
  have hfs : Measurable (fun u : ℝ × ℝ => f (spherePoint u.1 u.2)) := hf.comp spherePoint_measurable
  rw [lintegral_const_mul _ hfs.lintegral_prod_left']
  rw [← lintegral_lintegral_swap hfs.aemeasurable]
  have hang (z : ℝ) := period_angles (fun a => f (spherePoint z a)) (by
    intro a
    simp [spherePoint, Real.cos_add_two_pi, Real.sin_add_two_pi])
  change ENNReal.ofReal (1 / 3) * (∫⁻ z in Ioo (-1 : ℝ) 1, ∫⁻ a in Ioo (-π) π,
    f (spherePoint z a)) = _
  simp_rw [hang]
  rw [restrict_Ioo_eq_restrict_Icc, ← lintegral_prod _ hfs.aemeasurable]


private def sphereLaw := Measure.map (fun u : ℝ × ℝ => spherePoint (max (-1) (min 1 u.1)) u.2)
  qubitHaarParameters

private lemma sphereMap_measurable :
    Measurable (fun u : ℝ × ℝ => spherePoint (max (-1) (min 1 u.1)) u.2) := by
  have h : Measurable (fun u : ℝ × ℝ => (max (-1 : ℝ) (min 1 u.1),u.2)) :=
    (measurable_const.max (measurable_const.min measurable_fst)).prodMk measurable_snd
  exact spherePoint_measurable.comp h

private lemma clip_id_ae : ∀ᵐ u ∂qubitHaarParameters, max (-1) (min 1 u.1) = u.1 := by
  have h : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Icc (-1 : ℝ) 1)).prod
      (volume.restrict (Icc (0 : ℝ) (2 * π))), u.1 ∈ Icc (-1 : ℝ) 1 := by
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) (fun u hu => hu.1)
  unfold qubitHaarParameters
  refine Measure.ae_smul_measure h _ |>.mono ?_
  exact fun u hu => by rw [min_eq_right hu.2, max_eq_right hu.1]

private lemma sphereLaw_radial : sphereLaw = ENNReal.ofReal (3 / (4 * π)) • Measure.map radialProj ballMeasure := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [sphereLaw, lintegral_map hf sphereMap_measurable, lintegral_smul_measure,
    lintegral_map hf radialProj_measurable, radial_integral f hf]
  have he : (∫⁻ (a : ℝ × ℝ), f (spherePoint (max (-1) (min 1 a.1)) a.2) ∂qubitHaarParameters) =
      ∫⁻ a, f (spherePoint a.1 a.2) ∂qubitHaarParameters := by
    apply lintegral_congr_ae
    filter_upwards [clip_id_ae] with a ha
    rw [ha]
  rw [he, qubitHaarParameters, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

private lemma sphereLaw_isometry (T : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving T sphereLaw sphereLaw := by
  have h : MeasurePreserving T ballMeasure ballMeasure := by
    have hT := T.measurePreserving.restrict_preimage (measurableSet_ball (x := (0 : Space)) (ε := 1))
    have he : T ⁻¹' Metric.ball (0 : Space) 1 = Metric.ball 0 1 := by
      ext x
      simp [Metric.mem_ball, dist_zero_right]
    rwa [he] at hT
  refine ⟨T.continuous.measurable, ?_⟩
  rw [sphereLaw_radial, Measure.map_smul, Measure.map_map T.continuous.measurable radialProj_measurable]
  have he : (T : Space → Space) ∘ radialProj = radialProj ∘ T := by
    funext x
    simp [Function.comp_apply, radialProj]
  rw [he, ← Measure.map_map radialProj_measurable T.continuous.measurable, h.map_eq]

private def uniformZ : Measure ℝ := (1 / 2 : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1)

private lemma sphere_fst_law : Measure.map (fun a : Space => a.ofLp 2) sphereLaw = uniformZ := by
  have hfun : Measurable (fun a : Space => a.ofLp 2) :=
    (measurable_pi_apply 2).comp (PiLp.volume_preserving_ofLp (ι := Fin 3)).measurable
  rw [sphereLaw, Measure.map_map hfun sphereMap_measurable]
  change Measure.map (fun u : ℝ × ℝ => max (-1) (min 1 u.1)) qubitHaarParameters = _
  rw [Measure.map_congr (g := Prod.fst) clip_id_ae, qubitHaarParameters, Measure.map_smul]
  simp only [Measure.map_fst_prod, Measure.restrict_apply_univ, Real.volume_Icc, NNReal.smul_def,
    smul_smul, uniformZ, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (4 * π))]
  congr 1
  rw [show 2 * π - 0 = 2 * π by ring, show 1 / (4 * π) * (2 * π) = (1 / 2 : ℝ) by
    field_simp [Real.pi_ne_zero] <;> norm_num]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num


private instance uniformZ_probability : IsProbabilityMeasure uniformZ := by
  constructor
  rw [uniformZ, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private instance qubitHaarParameters_probability : IsProbabilityMeasure qubitHaarParameters := by
  have hm : Measurable (fun u : ℝ × ℝ => max (-1 : ℝ) (min 1 u.1)) := by fun_prop
  have hfst : Measurable (fun a : Space => a.ofLp 2) :=
    (measurable_pi_apply 2).comp (PiLp.volume_preserving_ofLp (ι := Fin 3)).measurable
  have he := (Measure.map_map hfst sphereMap_measurable (μ := qubitHaarParameters)).symm.trans sphere_fst_law
  change Measure.map (fun u : ℝ × ℝ => max (-1) (min 1 u.1)) qubitHaarParameters = uniformZ at he
  haveI : IsProbabilityMeasure (Measure.map (fun u : ℝ × ℝ => max (-1) (min 1 u.1))
      qubitHaarParameters) := he.symm ▸ uniformZ_probability
  exact Measure.isProbabilityMeasure_of_map (fun u : ℝ × ℝ => max (-1) (min 1 u.1))

private def blochVector (u : ℝ × ℝ) : Space := spherePoint (max (-1) (min 1 u.1)) u.2

private lemma projection_law (b : Space) :
    Measure.map (fun u : ℝ × ℝ => ⟪b, blochVector u⟫_ℝ) qubitHaarParameters =
      Measure.map (fun z : ℝ => ‖b‖ * z) uniformZ := by
  have hb : Measurable (fun v : Space => ⟪b, v⟫_ℝ) := (continuous_const.inner continuous_id).measurable
  change Measure.map ((fun v : Space => ⟪b,v⟫_ℝ) ∘ blochVector) qubitHaarParameters = _
  unfold blochVector
  rw [← Measure.map_map hb sphereMap_measurable]
  change Measure.map (fun v : Space => ⟪b,v⟫_ℝ) sphereLaw = _
  let e : Space := PiLp.single 2 (2 : Fin 3) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let w : Space := ‖b‖ • e
  have hw : ‖w‖ = ‖b‖ := by simp [w, norm_smul, he]
  let T := (ℝ ∙ (b - w))ᗮ.reflection
  have hT : T b = w := Submodule.reflection_sub hw.symm
  rw [← (sphereLaw_isometry T).map_eq, Measure.map_map hb T.continuous.measurable]
  have h : (fun v : Space => ⟪b, v⟫_ℝ) ∘ T =
      (fun z : ℝ => ‖b‖ * z) ∘ (fun v : Space => v.ofLp 2) := by
    funext v
    change ⟪b, T v⟫_ℝ = ‖b‖ * v.ofLp 2
    rw [← T.inner_map_map, hT]
    change ⟪‖b‖ • PiLp.single 2 (2 : Fin 3) (1 : ℝ), T (T v)⟫_ℝ = _
    rw [show T (T v) = v from Submodule.reflection_reflection _ _, real_inner_smul_left,
      EuclideanSpace.inner_single_left]
    simp
  have hfst : Measurable (fun a : Space => a.ofLp 2) :=
    (measurable_pi_apply 2).comp (PiLp.volume_preserving_ofLp (ι := Fin 3)).measurable
  rw [h, ← Measure.map_map (by fun_prop : Measurable (fun z : ℝ => ‖b‖ * z)) hfst, sphere_fst_law]

end SliceSphere


noncomputable section
open QAlgorithms.Papers.Independent.Claimed50.P03
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

-- Rademacher approximation for the uniform distribution on an interval.
namespace SliceUniform

private def uniformZ : Measure ℝ := (1 / 2 : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1)

private instance : IsProbabilityMeasure uniformZ := by
  constructor
  rw [uniformZ, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private def signLaw (ι : Type*) [Fintype ι] [MeasurableSpace ι] : Measure ι :=
  ((Fintype.card ι : ℝ≥0∞)⁻¹) • Measure.count

private instance {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] : IsProbabilityMeasure (signLaw ι) := by
  constructor
  rw [signLaw, Measure.smul_apply, ← Finset.coe_univ, Measure.count_apply_finset Finset.univ, Finset.card_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)

private lemma signLaw_singleton {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (i : ι) : signLaw ι {i} = (Fintype.card ι : ℝ≥0∞)⁻¹ := by
  simp [signLaw, Measure.smul_apply]

private lemma integral_signLaw {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (f : ι → ℝ) :
    ∫ i, f i ∂signLaw ι = (∑ i, f i) / Fintype.card ι := by
  rw [signLaw, integral_smul_measure, integral_count, ENNReal.toReal_inv]
  simp [div_eq_inv_mul]

private lemma pi_signLaw {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measure.pi (fun _ : ι => signLaw Bool) = signLaw (ι → Bool) := by
  classical
  apply Measure.ext_of_singleton
  intro x
  have hs : {x} = Set.univ.pi (fun i => {x i}) := by ext y; simp [funext_iff]
  rw [hs, Measure.pi_pi, ← hs, signLaw_singleton, Fintype.card_fun, Fintype.card_bool]
  simp_rw [signLaw_singleton, Fintype.card_bool]
  rw [Finset.prod_const, Finset.card_univ, ← ENNReal.inv_pow]
  norm_cast

private lemma map_affine (b : ℝ) :
    Measure.map (fun z : ℝ => (z + b) / 2) uniformZ =
      volume.restrict (Icc ((-1+b)/2) ((1+b)/2)) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.addRight b).toMeasurableEquiv.trans
    (Homeomorph.mulRight₀ (1 / 2 : ℝ) (by norm_num)).toMeasurableEquiv
  have he : (e : ℝ → ℝ) = fun z => (z+b)/2 := by
    funext z
    change (z+b)*(1/2) = _
    ring
  have hp : Measure.map e (volume : Measure ℝ) = (2 : ℝ≥0∞) • volume := by
    change Measure.map ((fun z : ℝ => z * (1 / 2)) ∘ (fun z : ℝ => z + b)) volume = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), map_add_right_eq_self,
      Real.map_volume_mul_right (by norm_num)]
    norm_num
  have hs : e '' Icc (-1 : ℝ) 1 = Icc ((-1+b)/2) ((1+b)/2) := by
    ext t
    simp only [Set.mem_image, he, Set.mem_Icc]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · intro ht
      exact ⟨2*t-b, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
  have her := e.restrict_map volume (e '' Icc (-1 : ℝ) 1)
  rw [Set.preimage_image_eq _ e.injective] at her
  rw [← he, uniformZ, Measure.map_smul, ← her, hp, hs,
    Measure.restrict_smul, smul_smul]
  rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_smul]

private lemma uniform_split : MeasurePreserving
    (fun x : Bool × ℝ => (x.2 + rademacherValue x.1) / 2)
    ((signLaw Bool).prod uniformZ) uniformZ where
  measurable := by
    have hm : Measurable (fun b : Bool => rademacherValue b) := measurable_of_finite _
    exact (measurable_snd.add (hm.comp measurable_fst)).div_const _
  map_eq := by
    have hsign : signLaw Bool = (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true) := by
      apply Measure.ext_of_singleton
      intro b
      cases b <;> simp [signLaw_singleton, Measure.smul_apply]
    rw [hsign, Measure.prod_smul_left, Measure.add_prod, Measure.map_smul, Measure.map_add]
    rw [Measure.dirac_prod, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    change (1 / 2 : ℝ≥0∞) • (Measure.map (fun z : ℝ => (z+1)/2) uniformZ +
      Measure.map (fun z : ℝ => (z+(-1))/2) uniformZ) = uniformZ
    rw [map_affine, map_affine]
    norm_num
    have hleft : Icc (-1 : ℝ) 0 =ᵐ[volume] Ioc (-1) 0 := Ioc_ae_eq_Icc.symm
    have hright : Icc (0 : ℝ) 1 =ᵐ[volume] Ioc 0 1 := Ioc_ae_eq_Icc.symm
    rw [Measure.restrict_congr_set hright, Measure.restrict_congr_set hleft, ← smul_add, add_comm (volume.restrict (Ioc (0 : ℝ) 1)),
      ← Measure.restrict_union (Ioc_disjoint_Ioc_of_le (le_refl (0 : ℝ))) measurableSet_Ioc,
      Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num), restrict_Ioc_eq_restrict_Icc]
    simp [uniformZ, one_div]
    exact (measurable_snd.add ((measurable_of_finite rademacherValue).comp measurable_fst)).div_const _

private def sampleBits (m : ℕ) (σ : Fin m → Bool) (z : ℝ) : ℝ :=
  (∑ k : Fin m, (1 / 2 : ℝ) ^ (k.val + 1) * rademacherValue (σ k)) +
    (1 / 2 : ℝ)^m * z

private lemma sampleBits_succ (m : ℕ) (σ : Fin (m+1) → Bool) (z : ℝ) :
    sampleBits (m+1) σ z =
      (sampleBits m (fun k => σ k.succ) z + rademacherValue (σ 0)) / 2 := by
  unfold sampleBits
  rw [Fin.sum_univ_succ, add_div, add_div, pow_succ (1 / 2 : ℝ) m]
  have he : (∑ i : Fin m, (1 / 2 : ℝ) ^ (i.succ.val + 1) * rademacherValue (σ i.succ)) =
      ∑ i : Fin m, (1 / 2 : ℝ) ^ (i.val + 1) * rademacherValue (σ i.succ) / 2 := by
    exact Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ]; ring
  rw [he, ← Finset.sum_div]
  simp only [Fin.val_zero, zero_add, pow_one]
  ring


private lemma sampleBits_preserving (m : ℕ) : MeasurePreserving
    (fun x : (Fin m → Bool) × ℝ => sampleBits m x.1 x.2)
    ((signLaw (Fin m → Bool)).prod uniformZ) uniformZ := by
  induction m with
  | zero =>
    have he : (fun x : (Fin 0 → Bool) × ℝ => sampleBits 0 x.1 x.2) = Prod.snd := by
      funext x; simp [sampleBits]
    rw [he]
    exact measurePreserving_snd
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Bool) 0
    have he : MeasurePreserving e (signLaw (Fin (m+1) → Bool))
        ((signLaw Bool).prod (signLaw (Fin m → Bool))) := by
      rw [← pi_signLaw, ← pi_signLaw]
      exact measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => signLaw Bool) 0
    have h := uniform_split.comp ((MeasurePreserving.id (signLaw Bool)).prod ih) |>.comp
      ((measurePreserving_prodAssoc (signLaw Bool) (signLaw (Fin m → Bool)) uniformZ).comp
        (he.prod (MeasurePreserving.id uniformZ)))
    convert h using 1 <;> try rfl
    funext x
    rw [sampleBits_succ]
    rfl

private lemma sampleProduct_preserving {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) :
    MeasurePreserving
      (fun x : (ι → Fin m → Bool) × (ι → ℝ) => fun j => sampleBits m (x.1 j) (x.2 j))
      ((Measure.pi fun _ : ι => signLaw (Fin m → Bool)).prod (Measure.pi fun _ : ι => uniformZ))
      (Measure.pi fun _ : ι => uniformZ) := by
  have h := measurePreserving_pi
    (fun _ : ι => (signLaw (Fin m → Bool)).prod uniformZ) (fun _ : ι => uniformZ)
    (fun _ => sampleBits_preserving m)
  exact h.comp (measurePreserving_arrowProdEquivProdArrow (Fin m → Bool) ℝ ι
    (fun _ => signLaw (Fin m → Bool)) (fun _ => uniformZ)).symm

private lemma rect_signLaw {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) :
    Measure.pi (fun _ : ι => signLaw (Fin m → Bool)) = signLaw (ι → Fin m → Bool) := by
  apply Measure.ext_of_singleton
  intro x
  have hs : {x} = Set.univ.pi (fun i => {x i}) := by ext y; simp [funext_iff]
  rw [hs, Measure.pi_pi, ← hs, signLaw_singleton, Fintype.card_fun]
  simp_rw [signLaw_singleton]
  rw [Finset.prod_const, Finset.card_univ, ← ENNReal.inv_pow, Nat.cast_pow]

private lemma signLaw_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ]
    [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] (e : ι ≃ κ) :
    MeasurePreserving e (signLaw ι) (signLaw κ) where
  measurable := measurable_of_finite _
  map_eq := by
    apply Measure.ext_of_singleton
    intro x
    have he : e ⁻¹' {x} = {e.symm x} := by ext y; simp [Equiv.eq_symm_apply]
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton x), he,
      signLaw_singleton, signLaw_singleton, Fintype.card_congr e]

private lemma rademacher_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ∀ (n : ℕ) (a : Fin n → ℝ), Real.sqrt (∑ i, a i ^ 2) / Real.sqrt 2 ≤
      signAverage n (fun σ => |∑ i, a i * rademacherValue (σ i)|))
    (a : ι → ℝ) : Real.sqrt (∑ i, a i ^ 2) / Real.sqrt 2 ≤
      ∫ σ : ι → Bool, |∑ i, a i * rademacherValue (σ i)| ∂signLaw (ι → Bool) := by
  let e := Fintype.equivFin ι
  let e' : (ι → Bool) ≃ (Fin (Fintype.card ι) → Bool) := Equiv.arrowCongr e (Equiv.refl _)
  let f (σ : Fin (Fintype.card ι) → Bool) : ℝ := |∑ i, a (e.symm i) * rademacherValue (σ i)|
  have hle := L (Fintype.card ι) (a ∘ e.symm)
  have he : (∑ i, a (e.symm i) ^ 2) = ∑ i, a i ^ 2 := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hcomp : f ∘ e' = fun σ : ι → Bool => |∑ i, a i * rademacherValue (σ i)| := by
    funext σ
    apply congrArg abs
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  change Real.sqrt (∑ i, a (e.symm i) ^ 2) / Real.sqrt 2 ≤ signAverage (Fintype.card ι) f at hle
  rw [he] at hle
  rw [← hcomp]
  change _ ≤ ∫ σ, f (e' σ) ∂signLaw (ι → Bool)
  rw [← integral_map (signLaw_reindex e').aemeasurable
    (measurable_of_finite f).aestronglyMeasurable, (signLaw_reindex e').map_eq, integral_signLaw]
  simpa [signAverage, Fintype.card_fun, Fintype.card_bool] using hle


private lemma integral_uniformZ_id : (∫ z : ℝ, z ∂uniformZ) = 0 := by
  rw [uniformZ, integral_smul_measure, ← restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [show (∫ z : ℝ in (-1 : ℝ)..1, z) = (∫ z : ℝ in (-1 : ℝ)..1, z ^ 1) by simp,
    integral_pow]
  norm_num

private lemma uniformZ_ae (ι : Type*) [Fintype ι] :
    ∀ᵐ z ∂Measure.pi (fun _ : ι => uniformZ), ∀ i, |z i| ≤ 1 := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ z : ℝ ∂uniformZ, |z| ≤ 1 := by
    apply Measure.ae_smul_measure _ (1 / 2 : ℝ≥0∞)
    exact ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => abs_le.mpr hx)
  exact (measurePreserving_eval (fun _ : ι => uniformZ) i).quasiMeasurePreserving.ae h

private lemma uniform_linear_int {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    (∫ z : ι → ℝ, ∑ j, b j * z j ∂Measure.pi (fun _ : ι => uniformZ)) = 0 := by
  have hi (j : ι) : Integrable (fun z : ι → ℝ => b j * z j) (Measure.pi (fun _ => uniformZ)) := by
    refine Integrable.of_bound ((measurable_pi_apply j).const_mul _).aestronglyMeasurable |b j| ?_
    filter_upwards [uniformZ_ae ι] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    simpa using mul_le_mul_of_nonneg_left (hz j) (abs_nonneg (b j))
  rw [integral_finsetSum _ (fun j _ => hi j)]
  apply Finset.sum_eq_zero
  intro j _
  rw [integral_const_mul]
  let h := measurePreserving_eval (fun _ : ι => uniformZ) j
  have hval : (∫ z : ι → ℝ, z j ∂Measure.pi (fun _ => uniformZ)) = ∫ z : ℝ, z ∂uniformZ := by
    have hi : Measurable (fun z : ℝ => z) := measurable_id
    exact (integral_map h.aemeasurable hi.aestronglyMeasurable).symm.trans (by rw [h.map_eq])
  rw [hval]
  rw [integral_uniformZ_id, mul_zero]

private lemma uniform_bits_abs {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (m : ℕ) :
    (∫ σ : ι → Fin m → Bool, |∑ j, b j * ∑ k : Fin m, (1 / 2 : ℝ) ^ (k.val + 1) *
      rademacherValue (σ j k)| ∂signLaw (ι → Fin m → Bool)) ≤
    ∫ z : ι → ℝ, |∑ j, b j * z j| ∂Measure.pi (fun _ : ι => uniformZ) := by
  let f (σ : ι → Fin m → Bool) : ℝ := ∑ j, b j * ∑ k : Fin m,
    (1 / 2 : ℝ) ^ (k.val + 1) * rademacherValue (σ j k)
  let g (z : ι → ℝ) := (1 / 2 : ℝ)^m * ∑ j, b j * z j
  let P := Measure.pi (fun _ : ι => uniformZ)
  let S := signLaw (ι → Fin m → Bool)
  have hg : Measurable g := by unfold g; fun_prop
  have hf : Measurable f := measurable_of_finite _
  have hgt : ∀ᵐ z ∂P, ‖g z‖ ≤ (1 / 2 : ℝ)^m * (∑ j, |b j|) := by
    filter_upwards [uniformZ_ae ι] with z hz
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ m)]
    gcongr
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (hz j) (abs_nonneg (b j))
  have hfg : Integrable (fun x : (ι → Fin m → Bool) × (ι → ℝ) => |f x.1 + g x.2|) (S.prod P) := by
    change Integrable (fun x : (ι → Fin m → Bool) × (ι → ℝ) => ‖f x.1 + g x.2‖) (S.prod P)
    apply Integrable.norm
    apply Integrable.add
    · exact (show Integrable f S from Integrable.of_finite).comp_fst P
    · exact (show Integrable g P from Integrable.of_bound hg.aestronglyMeasurable _ hgt).comp_snd S
  let hP := sampleProduct_preserving (ι := ι) m
  rw [rect_signLaw] at hP
  change (∫ σ, |f σ| ∂S) ≤ _
  have hm : Measurable (fun z : ι → ℝ => |∑ j, b j * z j|) := by fun_prop
  rw [← hP.map_eq, integral_map hP.aemeasurable hm.aestronglyMeasurable]
  have hsample (x : (ι → Fin m → Bool) × (ι → ℝ)) :
      (∑ j, b j * sampleBits m (x.1 j) (x.2 j)) = f x.1 + g x.2 := by
    simp only [sampleBits, mul_add, Finset.sum_add_distrib, f, g, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hsample]
  rw [integral_prod _ hfg]
  refine integral_mono (Integrable.of_finite) hfg.integral_prod_left ?_
  intro σ
  have hzero : (∫ z, g z ∂P) = 0 := by dsimp only [g, P]; rw [integral_const_mul, uniform_linear_int, mul_zero]
  have hmean : (∫ z, f σ + g z ∂P) = f σ := by
    rw [integral_add (integrable_const _) (Integrable.of_bound hg.aestronglyMeasurable _ hgt),
      hzero, add_zero, integral_const, probReal_univ, one_smul]
  change |f σ| ≤ ∫ z, |f σ + g z| ∂P
  have htriangle := abs_integral_le_integral_abs (μ := P) (f := fun z => f σ + g z)
  rwa [hmean] at htriangle


private lemma uniform_khintchine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ∀ (n : ℕ) (a : Fin n → ℝ), Real.sqrt (∑ i, a i ^ 2) / Real.sqrt 2 ≤
      signAverage n (fun σ => |∑ i, a i * rademacherValue (σ i)|)) (b : ι → ℝ) :
    Real.sqrt (∑ j, b j ^ 2) / Real.sqrt 6 ≤
      ∫ z : ι → ℝ, |∑ j, b j * z j| ∂Measure.pi (fun _ : ι => uniformZ) := by
  have hpartial (m : ℕ) :
      Real.sqrt ((∑ j, b j ^ 2) * ((1 - (1 / 4 : ℝ)^m) / 3)) / Real.sqrt 2 ≤
        ∫ z : ι → ℝ, |∑ j, b j * z j| ∂Measure.pi (fun _ : ι => uniformZ) := by
    let a (jk : ι × Fin m) := b jk.1 * (1 / 2 : ℝ) ^ (jk.2.val + 1)
    let e : ((ι × Fin m) → Bool) ≃ (ι → Fin m → Bool) := (Equiv.curry _ _ _)
    have h := rademacher_general L a
    have hsum : (∑ jk, a jk ^ 2) = (∑ j, b j ^ 2) * ((1 - (1 / 4 : ℝ)^m) / 3) := by
      have hgeom (l : ℕ) : (∑ k : Fin l, ((1 / 2 : ℝ) ^ (k.val + 1)) ^ 2) = (1 - (1 / 4 : ℝ)^l) / 3 := by
        induction l with
        | zero => simp
        | succ l ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last] at *
          rw [ih, pow_succ (1 / 4 : ℝ) l, pow_succ (1 / 2 : ℝ) l,
            show (1 / 4 : ℝ)^l = ((1 / 2 : ℝ)^l)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num]
          ring
      rw [Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hgeom m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [a]
      ring
    rw [hsum] at h
    have htransform (σ : ι × Fin m → Bool) :
        (∑ jk, a jk * rademacherValue (σ jk)) =
          ∑ j, b j * ∑ k : Fin m, (1 / 2 : ℝ) ^ (k.val + 1) * rademacherValue (e σ j k) := by
      rw [Fintype.sum_prod_type]
      simp only [a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by simp [e, mul_assoc]
    simp_rw [htransform] at h
    let F (σ : ι → Fin m → Bool) : ℝ := |∑ j, b j * ∑ k : Fin m,
      (1 / 2 : ℝ) ^ (k.val + 1) * rademacherValue (σ j k)|
    change _ ≤ ∫ σ, F (e σ) ∂signLaw ((ι × Fin m) → Bool) at h
    rw [← integral_map (signLaw_reindex e).aemeasurable
      (measurable_of_finite F).aestronglyMeasurable, (signLaw_reindex e).map_eq] at h
    exact h.trans (uniform_bits_abs b m)
  have hlim : Tendsto (fun m : ℕ => Real.sqrt ((∑ j, b j ^ 2) *
      ((1 - (1 / 4 : ℝ)^m) / 3)) / Real.sqrt 2) atTop
      (𝓝 (Real.sqrt ((∑ j, b j ^ 2) * (1 / 3)) / Real.sqrt 2)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    have h₁ : Tendsto (fun m : ℕ => 1 - (1 / 4 : ℝ) ^ m) atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h
    have h₂ := ((tendsto_const_nhds (x := (∑ j, b j ^ 2))).mul (h₁.div_const 3)).sqrt
    exact h₂.div_const (Real.sqrt 2)
  have h := le_of_tendsto' hlim hpartial
  have hc : Real.sqrt ((∑ j, b j ^ 2) * (1 / 3)) / Real.sqrt 2 =
      Real.sqrt (∑ j, b j ^ 2) / Real.sqrt 6 := by
    rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_div (by norm_num), Real.sqrt_one,
      mul_one_div, div_div, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rwa [hc] at h

end SliceUniform


-- Iteration over independent replicas.
namespace SliceTensor

open SliceEstimates SliceSphere SliceUniform
open scoped ENNReal NNReal Topology InnerProductSpace

private abbrev Site := ℝ × ℝ
private abbrev Label (ι : Type*) := ι × Fin 3
private abbrev Row (ι : Type*) := ι → Site
private abbrev Rows (ι : Type*) (m : ℕ) := Fin m → Row ι
private abbrev Words (ι : Type*) (m : ℕ) := Fin m → Label ι
private abbrev rowLaw (ι : Type*) [Fintype ι] [DecidableEq ι] := haarProductLaw ι
private abbrev rowsLaw (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) :=
  Measure.pi (fun _ : Fin m => rowLaw ι)

private lemma blochVector_apply (u : Site) (p : Fin 3) : (blochVector u).ofLp p = blochCoord u p := by
  fin_cases p <;> rfl

private lemma cont_blochCoord (p : Fin 3) : Continuous (fun u : Site => blochCoord u p) := by
  have hz : Continuous clipZ := by unfold clipZ; fun_prop
  have hr : Continuous blochRadius := by unfold blochRadius; fun_prop
  fin_cases p
  · exact hr.mul (Real.continuous_cos.comp continuous_snd)
  · exact hr.mul (Real.continuous_sin.comp continuous_snd)
  · exact hz

private lemma abs_blochCoord (u : Site) (p : Fin 3) : |blochCoord u p| ≤ 1 := by
  have hcl : |clipZ u| ≤ 1 := abs_le.mpr (clipZ_bounds u)
  have hr : blochRadius u ≤ 1 := by
    unfold blochRadius
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 - clipZ u ^ 2 ≤ 1 by nlinarith)
  have hr0 : 0 ≤ blochRadius u := Real.sqrt_nonneg _
  fin_cases p
  · change |blochRadius u * Real.cos u.2| ≤ 1
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_one₀ hr (abs_nonneg _) (Real.abs_cos_le_one _)
  · change |blochRadius u * Real.sin u.2| ≤ 1
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_one₀ hr (abs_nonneg _) (Real.abs_sin_le_one _)
  · exact hcl

private lemma row_khintchine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ∀ (n : ℕ) (a : Fin n → ℝ), Real.sqrt (∑ i, a i ^ 2) / Real.sqrt 2 ≤
      signAverage n (fun σ => |∑ i, a i * rademacherValue (σ i)|))
    (c : Label ι → ℝ) : Real.sqrt (∑ j, c j ^ 2) / Real.sqrt 6 ≤
      ∫ u : Row ι, |∑ j, c j * blochCoord (u j.1) j.2| ∂rowLaw ι := by
  let b (i : ι) : Space := WithLp.toLp 2 (fun p => c (i,p))
  have hproj (i : ι) : Measure.map (fun u : Site => ⟪b i, blochVector u⟫_ℝ) qubitHaarParameters =
      Measure.map (fun z : ℝ => ‖b i‖ * z) SliceUniform.uniformZ := projection_law (b i)
  have hμ (i : ι) : IsProbabilityMeasure (Measure.map (fun z : ℝ => ‖b i‖ * z) SliceUniform.uniformZ) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  let cp (i : ι) (u : Site) := ⟪b i, blochVector u⟫_ℝ
  have hcp (i : ι) : Measurable (cp i) := ((continuous_const.inner continuous_id).measurable).comp sphereMap_measurable
  have hp := measurePreserving_pi (fun _ : ι => qubitHaarParameters)
    (fun i : ι => Measure.map (fun z : ℝ => ‖b i‖ * z) SliceUniform.uniformZ)
    (fun i => ⟨hcp i, hproj i⟩)
  have hz := measurePreserving_pi (fun _ : ι => SliceUniform.uniformZ)
    (fun i : ι => Measure.map (fun z : ℝ => ‖b i‖ * z) SliceUniform.uniformZ)
    (fun i => ⟨by fun_prop, rfl⟩)
  let F (a : ι → ℝ) := |∑ i, a i|
  have hF : Measurable F := by unfold F; fun_prop
  have hrewrite (u : Row ι) : F (fun i => cp i (u i)) = |∑ j, c j * blochCoord (u j.1) j.2| := by
    unfold F
    apply congrArg abs
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [cp, PiLp.inner_apply, RCLike.inner_apply, b, blochVector_apply, mul_comm]
  have hq : (∫ u : Row ι, F (fun i => cp i (u i)) ∂rowLaw ι) =
      ∫ z : ι → ℝ, |∑ j, ‖b j‖ * z j| ∂Measure.pi (fun _ => SliceUniform.uniformZ) := by
    change (∫ u, F ((fun (u : Row ι) i => cp i (u i)) u) ∂rowLaw ι) =
      ∫ z, F ((fun (z : ι → ℝ) i => ‖b i‖ * z i) z) ∂Measure.pi (fun _ => SliceUniform.uniformZ)
    unfold rowLaw haarProductLaw
    rw [← integral_map hp.aemeasurable hF.aestronglyMeasurable, hp.map_eq,
      ← hz.map_eq, integral_map hz.aemeasurable hF.aestronglyMeasurable]
  have hs : (∑ i, ‖b i‖ ^ 2) = ∑ j, c j ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [b, Real.norm_eq_abs, sq_abs]
  have h := uniform_khintchine L (fun i => ‖b i‖)
  rw [hs, ← hq] at h
  simpa only [hrewrite, rowLaw] using h

private def poly {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (c : Words ι m → ℝ) (x : Rows ι m) : ℝ :=
  ∑ w, c w * ∏ s, blochCoord (x s (w s).1) (w s).2

private lemma continuous_poly {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (c : Words ι m → ℝ) : Continuous (poly c) := by
  unfold poly
  refine continuous_finsetSum _ (fun w _ => continuous_const.mul (continuous_finsetProd _ ?_))
  exact fun s _ => (cont_blochCoord (w s).2).comp ((continuous_apply _).comp (continuous_apply _))

private lemma abs_poly_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (c : Words ι m → ℝ) (x : Rows ι m) : |poly c x| ≤ ∑ w, |c w| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [abs_mul, Finset.abs_prod]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun s _ => abs_blochCoord _ _)

private lemma integral_euclidean_bound {X J : Type*} [MeasurableSpace X] [Fintype J]
    [DecidableEq J] (μ : Measure X) [IsFiniteMeasure μ] (v : X → J → ℝ)
    (hv : ∀ j, Measurable (fun x => v x j)) (C : ℝ) (hC : ∀ x j, |v x j| ≤ C) :
    Real.sqrt (∑ j, (∫ x, |v x j| ∂μ) ^ 2) ≤ ∫ x, Real.sqrt (∑ j, v x j ^ 2) ∂μ := by
  let g (x : X) : EuclideanSpace ℝ J := WithLp.toLp 2 (fun j => |v x j|)
  have hg : Measurable g := (PiLp.volume_preserving_toLp J).measurable.comp
    (measurable_pi_lambda _ fun j => (hv j).abs)
  have hnorm (x : X) : ‖g x‖ = Real.sqrt (∑ j, v x j ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [g, Real.norm_eq_abs, sq_abs]
  have hi : Integrable g μ := by
    refine Integrable.of_bound hg.aestronglyMeasurable (Real.sqrt (∑ _j : J, (max C 0) ^ 2)) ?_
    filter_upwards [] with x
    rw [hnorm]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
    rw [← sq_abs (v x j)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hC x j).trans (le_max_left _ _)) _
  have hcoord (j : J) : (∫ x, g x ∂μ).ofLp j = ∫ x, |v x j| ∂μ := by
    let proj : EuclideanSpace ℝ J →L[ℝ] ℝ := PiLp.proj 2 (fun _ : J => ℝ) j
    exact (proj.integral_comp_comm hi).symm
  have h := norm_integral_le_integral_norm g (μ := μ)
  rw [EuclideanSpace.norm_eq] at h
  simp_rw [hnorm, hcoord, Real.norm_eq_abs, sq_abs] at h
  exact h


private lemma poly_khintchine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ∀ (n : ℕ) (a : Fin n → ℝ), Real.sqrt (∑ i, a i ^ 2) / Real.sqrt 2 ≤
      signAverage n (fun σ => |∑ i, a i * rademacherValue (σ i)|))
    (m : ℕ) (c : Words ι m → ℝ) :
    (1 / Real.sqrt 6) ^ m * Real.sqrt (∑ w, c w ^ 2) ≤
      ∫ x, |poly c x| ∂rowsLaw ι m := by
  haveI : IsProbabilityMeasure (rowLaw ι) := by unfold rowLaw haarProductLaw; infer_instance
  induction m with
  | zero =>
    let w : Words ι 0 := Fin.elim0
    letI : Unique (Words ι 0) := ⟨⟨w⟩, fun x => funext fun i => Fin.elim0 i⟩
    have he (x : Rows ι 0) : poly c x = c (default : Words ι 0) := by simp [poly]
    simp_rw [he]
    simp [Real.sqrt_sq_eq_abs]
  | succ m ih =>
    let eA := Fin.insertNthEquiv (fun _ : Fin (m+1) => Row ι) 0
    let eW := Fin.insertNthEquiv (fun _ : Fin (m+1) => Label ι) 0
    let coeff (j : Label ι) (w : Words ι m) := c (eW (j,w))
    let v (x : Rows ι m) (j : Label ι) := poly (coeff j) x
    let μ := rowsLaw ι m
    let ν := rowLaw ι
    let F (p : Row ι × Rows ι m) := |∑ j : Label ι, v p.2 j * blochCoord (p.1 j.1) j.2|
    have hx (u : Row ι) (x : Rows ι m) : |poly c (eA (u,x))| = F (u,x) := by
      unfold poly F v
      apply congrArg abs
      rw [← Fintype.sum_equiv eW _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.prod_univ_succ, eA, eW, Fin.insertNthEquiv_zero, Fin.consEquiv_apply, Fin.cons_zero,
        Fin.cons_succ, coeff, poly, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    have hprod (p : Row ι × Rows ι m) : F p = |poly c (eA p)| := (hx p.1 p.2).symm
    have he : MeasurePreserving eA (ν.prod μ) (rowsLaw ι (m+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => ν) 0).symm
    have hF : Integrable F (ν.prod μ) := by
      have hC : Continuous (fun p : Row ι × Rows ι m => poly c (eA p)) := by
        apply (continuous_poly c).comp
        apply continuous_pi
        intro i
        refine Fin.cases ?_ (fun s => ?_) i
        · exact continuous_fst
        · exact (continuous_apply s).comp continuous_snd
      have hi : Integrable (fun p => |poly c (eA p)|) (ν.prod μ) :=
        Integrable.of_bound hC.abs.aestronglyMeasurable _ (Eventually.of_forall fun p => by
          simpa using abs_poly_le c (eA p))
      exact hi.congr (Eventually.of_forall fun p => (hprod p).symm)
    have hInt : (∫ y, |poly c y| ∂rowsLaw ι (m+1)) = ∫ p, F p ∂ν.prod μ := by
      simp_rw [hprod]
      exact ((integral_map he.aemeasurable (continuous_poly c).abs.aestronglyMeasurable).symm.trans
        (by rw [he.map_eq])).symm
    rw [hInt, integral_prod_symm F hF]
    have hmj (j : Label ι) : Measurable (fun x => v x j) := (continuous_poly (coeff j)).measurable
    have hbound (x : Rows ι m) (j : Label ι) : |v x j| ≤ ∑ k : Label ι, ∑ w, |coeff k w| :=
      (abs_poly_le (coeff j) x).trans (Finset.single_le_sum
        (fun k _ => Finset.sum_nonneg (fun w _ => abs_nonneg (coeff k w))) (Finset.mem_univ j))
    have hL2 : Integrable (fun x => Real.sqrt (∑ j, v x j ^ 2)) μ := by
      refine Integrable.of_bound ?_ (Real.sqrt (∑ _j : Label ι, (∑ k, ∑ w, |coeff k w|)^2)) ?_
      · exact (Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j _ => (hmj j).pow_const 2)).aestronglyMeasurable
      · filter_upwards [] with x
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        apply Real.sqrt_le_sqrt
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← sq_abs (v x j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbound x j) _
    let δ := 1 / Real.sqrt 6
    have hδ : 0 ≤ δ := by positivity
    have hstep : δ * (∫ x, Real.sqrt (∑ j, v x j ^ 2) ∂μ) ≤ ∫ x, ∫ u, F (u,x) ∂ν ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono (hL2.const_mul δ) hF.integral_prod_right ?_
      intro x
      let d : Label ι → ℝ := v x
      simpa only [F, d, δ, div_eq_mul_inv, one_mul, mul_comm] using row_khintchine L d
    have hnorm := integral_euclidean_bound μ v hmj _ hbound
    have hIH : δ^m * Real.sqrt (∑ w, c w ^ 2) ≤
        Real.sqrt (∑ j, (∫ x, |v x j| ∂μ)^2) := by
      rw [← Fintype.sum_equiv eW _ _ (fun _ => rfl), Fintype.sum_prod_type,
        ← Real.sqrt_sq (pow_nonneg hδ m), ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
      apply Real.sqrt_le_sqrt
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := ih (coeff j)
      have hnon : 0 ≤ δ^m * Real.sqrt (∑ w, coeff j w ^ 2) := mul_nonneg (pow_nonneg hδ m) (Real.sqrt_nonneg _)
      have hh := pow_le_pow_left₀ hnon hj 2
      rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hh
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hIH.trans hnorm) hδ).trans hstep

end SliceTensor


-- Deleted-word coefficient array and the optimized slice estimate.
namespace SliceBridge

open SliceEstimates SliceSphere SliceUniform SliceTensor
open Filter Set
open scoped ENNReal NNReal Topology

private def axisLabel (p : Fin 4) : Fin 3 := ⟨p.val - 1, by have := p.isLt; omega⟩

private lemma pauliAxis_axisLabel (p : Fin 4) (hp : p ≠ 0) : pauliAxis (axisLabel p) = p := by
  apply Fin.ext
  have := Fin.pos_iff_ne_zero.mpr hp
  simp [pauliAxis, axisLabel]
  omega

private lemma assignment_count {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}
    (P : I → Fin 4) (hP : pauliWeight P = q) : (assignments P q).card = q.factorial := by
  classical
  have he : Fintype.card (wordSupport P) = Fintype.card (Fin q) := by
    rw [Fintype.card_coe, Fintype.card_fin]; exact hP
  let e₀ := Fintype.equivOfCardEq he
  have h : (∑ f ∈ assignments P q, (1 : ℂ)) = ∑ _e : wordSupport P ≃ Fin q, (1 : ℂ) := by
    have hcount := g58a_reindex P (fun (_ : Fin q) (_ : I) => (1 : ℂ))
    simp only [Finset.prod_const_one] at hcount
    unfold assignments
    rw [hcount]
    refine Finset.sum_bij' (fun F hF => Equiv.ofBijective F (Finset.mem_filter.mp hF).2)
      (fun E _ => ⇑E) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
    · intro E _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact E.bijective
    · intro F _; rfl
    · intro E _; ext x; rfl
    · intro F _; rfl
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, mul_one, nsmul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_equiv e₀, he, Fintype.card_fin] at h
  exact_mod_cast h

private def deletedWords {n q : ℕ} (i : Fin n) (p : Fin 3) : Finset (Fin n → Fin 4) :=
  Finset.univ.filter (fun P => pauliWeight P = q + 1 ∧ P i = pauliAxis p)

private def restrictWord {n : ℕ} (i : Fin n) (P : Fin n → Fin 4) : OtherWires i → Fin 4 :=
  fun j => P j.val

private abbrev Term {n : ℕ} (i : Fin n) (q : ℕ) :=
  Σ _ : (Fin n → Fin 4), Fin q → OtherWires i

private def deletedTerms {n q : ℕ} (i : Fin n) (p : Fin 3) : Finset (Term i q) :=
  (deletedWords (q := q) i p).sigma (fun P => assignments (restrictWord i P) q)

private def termLabel {n q : ℕ} (i : Fin n) (z : Term i q) :
    Words (Fin n) q := fun s => ((z.2 s).val, axisLabel (z.1 (z.2 s).val))

private lemma mem_deletedTerms {n q : ℕ} {i : Fin n} {p : Fin 3} {z : Term i q} :
    z ∈ deletedTerms i p ↔ z.1 ∈ deletedWords (q := q) i p ∧ z.2 ∈ assignments (restrictWord i z.1) q :=
  Finset.mem_sigma

private lemma termLabel_inj {n q : ℕ} (i : Fin n) (p : Fin 3) :
    InjOn (termLabel (q := q) i) ↑(deletedTerms (q := q) i p) := by
  intro a ha b hb hab
  obtain ⟨ha₁,ha₂⟩ := mem_deletedTerms.mp ha
  obtain ⟨hb₁,hb₂⟩ := mem_deletedTerms.mp hb
  obtain ⟨_, hap⟩ := (Finset.mem_filter.mp ha₁).2
  obtain ⟨_, hbp⟩ := (Finset.mem_filter.mp hb₁).2
  obtain ⟨_, has⟩ := (Finset.mem_filter.mp ha₂).2
  obtain ⟨_, hbs⟩ := (Finset.mem_filter.mp hb₂).2
  have hwire (s : Fin q) : a.2 s = b.2 s := Subtype.ext (congrArg (fun F => (F s).1) hab)
  have hsupp (j : OtherWires i) : a.1 j.val ≠ 0 ↔ b.1 j.val ≠ 0 := by
    suffices hj : j ∈ wordSupport (restrictWord i a.1) ↔ j ∈ wordSupport (restrictWord i b.1) by
      have hmem (P : Fin n → Fin 4) : j ∈ wordSupport (restrictWord i P) ↔ P j.val ≠ 0 :=
        ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      exact (hmem a.1).symm.trans (hj.trans (hmem b.1))
    rw [← has, ← hbs, funext hwire]
  have hword : a.1 = b.1 := by
    funext j
    by_cases hj : j = i
    · subst j; exact hap.trans hbp.symm
    · let j' : OtherWires i := ⟨j, hj⟩
      by_cases h0 : a.1 j = 0
      · exact h0.trans (not_ne_iff.mp (fun hn => ((hsupp j').mpr hn) h0)).symm
      · have hm : j' ∈ Finset.univ.image a.2 := by
          rw [has]
          have h : restrictWord i a.1 j' ≠ 0 := h0
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hm
        have hp := congrArg (fun F => (F s).2) hab
        change axisLabel (a.1 (a.2 s).val) = axisLabel (b.1 (b.2 s).val) at hp
        rw [← hwire, hs] at hp
        have hp' := congrArg pauliAxis hp
        rwa [pauliAxis_axisLabel _ h0, pauliAxis_axisLabel _ ((hsupp j').mp h0)] at hp'
  cases a; cases b
  cases hword
  exact congrArg (Sigma.mk _) (funext hwire)

private def deletedCoeff {n q : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ) (i : Fin n) (p : Fin 3)
    (w : Words (Fin n) q) : ℝ :=
  ∑ z ∈ deletedTerms (q := q) i p, if termLabel i z = w then coefficient H z.1 else 0

private lemma deletedCoeff_sq {n q : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ)
    (i : Fin n) (p : Fin 3) :
    (∑ w, deletedCoeff (q := q) H i p w ^ 2) =
      (q.factorial : ℝ) * ∑ P ∈ deletedWords (q := q) i p, coefficient H P ^ 2 := by
  classical
  let S := deletedTerms (q := q) i p
  let T := termLabel (q := q) i
  have hs : ∀ w, (deletedCoeff H i p w) ^ 2 = ∑ z ∈ S, if T z = w then coefficient H z.1 ^ 2 else 0 := by
    intro w
    by_cases hw : w ∈ S.image T
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
      unfold deletedCoeff
      change (∑ a ∈ S, if T a = T z then coefficient H a.1 else 0) ^ 2 = _
      have hne (a : Term i q) (ha : a ∈ S) (h : a ≠ z) : ¬ T a = T z :=
        fun he => h (termLabel_inj i p ha hz he)
      rw [Finset.sum_eq_single_of_mem z hz (fun a ha h => if_neg (hne a ha h)),
        Finset.sum_eq_single_of_mem z hz (fun a ha h => if_neg (hne a ha h))]
      simp
    · have hz (z) (hz : z ∈ S) : ¬ T z = w := fun he => hw (he ▸ Finset.mem_image_of_mem T hz)
      simp only [deletedCoeff]
      rw [Finset.sum_eq_zero (fun z hz' => if_neg (hz z hz')), Finset.sum_eq_zero (fun z hz' => if_neg (hz z hz'))]
      norm_num
  simp_rw [hs]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold S deletedTerms
  rw [Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P HP => ?_
  have hw := (Finset.mem_filter.mp HP).2
  have hp : P i ≠ 0 := by rw [hw.2]; intro h; have h' := congrArg Fin.val h; simp [pauliAxis] at h'
  have hq : pauliWeight (restrictWord i P) = q := restrictWord_weight P i hw.1 hp
  change (∑ _e ∈ assignments (restrictWord i P) q, coefficient H P ^ 2) = _
  rw [Finset.sum_const, assignment_count _ hq, nsmul_eq_mul]


private lemma deletedCoeff_eval {n q : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ)
    (i : Fin n) (p : Fin 3) (x : Rows (Fin n) q) :
    poly (deletedCoeff H i p) x = (q : ℝ)^q * localBeta H (fun s j => haarQubit (x s j)) i p := by
  classical
  let rho (s : Fin q) (j : OtherWires i) := haarQubit (x s j.val)
  let A := deletedWords (q := q) i p
  have hdel : deletedSlice (q+1) H i p = ∑ P ∈ A,
      (coefficient H P : ℂ) • wordMatrix (restrictWord i P) := by
    unfold deletedSlice A deletedWords
    congr 1
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, pauliAxis]
  have hw (P : Fin n → Fin 4) (hP : P ∈ A) : pauliWeight (restrictWord i P) = q := by
    obtain ⟨h,Hpi⟩ := (Finset.mem_filter.mp hP).2
    apply restrictWord_weight P i h
    rw [Hpi]
    intro h0
    have h := congrArg Fin.val h0
    simp [pauliAxis] at h
  have hel := signedTrace_sum A (restrictWord i) (fun P => (coefficient H P : ℂ)) hw rho
    (fun _ _ => haarQubit_trace _)
  rw [← hdel] at hel
  have hreal (P : Fin n → Fin 4) (e : Fin q → OtherWires i) (he : e ∈ assignments (restrictWord i P) q) :
      (∏ s, (singlePauli (restrictWord i P (e s)) * rho s (e s)).trace) =
      ((∏ s, blochCoord (x s (e s).val) (axisLabel (P (e s).val)) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun s _ => ?_
    have hs := (Finset.mem_filter.mp he).2.2
    have hh : e s ∈ wordSupport (restrictWord i P) := hs ▸ Finset.mem_image_of_mem e (Finset.mem_univ s)
    have hnz : P (e s).val ≠ 0 := (Finset.mem_filter.mp hh).2
    change (singlePauli (P (e s).val) * haarQubit (x s (e s).val)).trace = _
    calc
      _ = (singlePauli (pauliAxis (axisLabel (P (e s).val))) * haarQubit (x s (e s).val)).trace := by
        rw [pauliAxis_axisLabel _ hnz]
      _ = _ := haarQubit_axis _ _
  have he (P : Fin n → Fin 4) : (assignmentTrace (restrictWord i P) rho).re =
      ∑ e ∈ assignments (restrictWord i P) q,
        ∏ s, blochCoord (x s (e s).val) (axisLabel (P (e s).val)) := by
    unfold assignmentTrace
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hreal P e he, Complex.ofReal_re]
  have hre := congrArg Complex.re hel
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow] at hre
  simp only [Complex.re_ofReal_mul, Complex.re_sum, signedTrace_re, he] at hre
  change (q : ℝ)^q * localBeta H (fun s j => haarQubit (x s j)) i p = _ at hre
  rw [hre]
  unfold poly deletedCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ z ∈ deletedTerms (q := q) i p,
        coefficient H z.1 * ∏ s, blochCoord (x s (termLabel i z s).1) (termLabel i z s).2 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = _ := by
      unfold deletedTerms
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.mul_sum]
      rfl

private lemma rows_curry {n q : ℕ} : MeasurePreserving (MeasurableEquiv.curry (Fin q) (Fin n) Site)
    (haarProductLaw (Fin q × Fin n)) (rowsLaw (Fin n) q) := by
  let e := MeasurableEquiv.curry (Fin q) (Fin n) Site
  suffices h : MeasurePreserving e.symm (rowsLaw (Fin n) q) (haarProductLaw (Fin q × Fin n)) by
    exact h.symm
  refine ⟨e.symm.measurable, ?_⟩
  unfold rowsLaw rowLaw haarProductLaw
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [e.symm.map_apply]
  have key : e.symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun a : Fin q => Set.univ.pi (fun b : Fin n => s (a,b))) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · exact fun h a b => h (a,b)
    · rintro h ⟨a,b⟩
      exact h a b
  rw [key, Measure.pi_pi, Fintype.prod_prod_type]
  simp_rw [Measure.pi_pi]


private lemma haar_product_probability (I : Type*) [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (haarProductLaw I) := by unfold haarProductLaw; infer_instance

private lemma cont_effectProb {I X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X]
    (H : Matrix (I → Bool) (I → Bool) ℂ) (rho : X → Matrix (I → Bool) (I → Bool) ℂ)
    (h : Continuous rho) : Continuous (fun x => effectProb H (rho x)) := by
  unfold effectProb Matrix.trace Matrix.diag
  exact Complex.continuous_re.comp (continuous_finsetSum _ (fun j _ =>
    (continuous_const.matrix_mul h).matrix_elem j j))

private lemma cont_productPath {I X : Type*} [Fintype I] [TopologicalSpace X] {q : ℕ}
    (rho : X → Fin q → I → Matrix Bool Bool ℂ) (h : ∀ s i, Continuous (fun x => rho x s i))
    (σ : Fin q → Bool) : Continuous (fun x => productPath 1 (rho x) σ) := by
  unfold productPath namedWireTensor
  apply continuous_matrix
  intro a b
  apply continuous_finsetProd
  intro i _
  let U : Matrix Bool Bool ℂ := (1 / 2 : ℂ) • 1
  let c : ℂ := ((1 : ℝ) / (q : ℝ) : ℝ)
  have hsum : Continuous (fun x : X => ∑ s, (rademacherValue (σ s) : ℂ) • (rho x s i - U)) := by
    refine continuous_finsetSum _ fun s _ => ?_
    exact ((h s i).sub (continuous_const (y := U))).const_smul (rademacherValue (σ s) : ℂ)
  have hm : Continuous (fun x => U + c • ∑ s, (rademacherValue (σ s) : ℂ) • (rho x s i - U)) :=
    continuous_const.add (hsum.const_smul c)
  have hc : c = (1 : ℂ) / (q : ℂ) := by dsimp [c]; push_cast; rfl
  exact hc ▸ hm.matrix_elem (a i) (b i)

private lemma cont_localBeta {n q : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ) (i : Fin n) (p : Fin 3) :
    Continuous (fun (u : Fin q × Fin n → Site) => localBeta H (fun s j => haarQubit (u (s,j))) i p) := by
  let coef := deletedCoeff (q := q) H i p
  have hc : Continuous (fun u : Fin q × Fin n → Site => poly coef (fun s j => u (s,j))) :=
    (continuous_poly coef).comp (continuous_pi fun s => continuous_pi fun j => continuous_apply (s,j))
  have hq : (q : ℝ)^q ≠ 0 := by
    cases q with
    | zero => simp
    | succ q => positivity
  have he : (fun u : Fin q × Fin n → Site => localBeta H (fun s j => haarQubit (u (s,j))) i p) =
      fun u => poly coef (fun s j => u (s,j)) / (q : ℝ)^q := by
    funext u
    rw [eq_div_iff hq, mul_comm]
    exact (deletedCoeff_eval H i p (fun s j => u (s,j))).symm
  rw [he]
  exact hc.div_const _

private def unitField (b : Fin 3 → ℝ) (p : Fin 3) : ℝ :=
  if Real.sqrt (∑ a, b a ^ 2) = 0 then (if p = 2 then 1 else 0)
  else b p / Real.sqrt (∑ a, b a ^ 2)

private lemma measurable_unitField (p : Fin 3) : Measurable (fun b => unitField b p) := by
  have h : Measurable (fun b : Fin 3 → ℝ => Real.sqrt (∑ a, b a ^ 2)) := by fun_prop
  exact Measurable.ite (h (measurableSet_singleton 0)) measurable_const ((measurable_pi_apply p).div h)

private lemma abs_unitField (b : Fin 3 → ℝ) (p : Fin 3) : |unitField b p| ≤ 1 := by
  unfold unitField
  split_ifs
  · norm_num
  · norm_num
  · rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_one (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ‹_›))]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ p)

private def fieldDensity (b : Fin 3 → ℝ) : Matrix Bool Bool ℂ :=
  (1 / 2 : ℂ) • (1 + ∑ p : Fin 3, (b p : ℂ) • singlePauli (pauliAxis p))

private lemma cont_fieldDensity : Continuous fieldDensity := by
  unfold fieldDensity
  have h (p : Fin 3) : Continuous (fun b : Fin 3 → ℝ => (b p : ℂ) • singlePauli (pauliAxis p)) :=
    (Complex.continuous_ofReal.comp (continuous_apply p)).smul continuous_const
  have hs := continuous_finsetSum Finset.univ (fun p _ => h p)
  exact ((continuous_const (y := (1 : Matrix Bool Bool ℂ))).add hs).const_smul (1 / 2 : ℂ)

private lemma localMaximizer_fieldDensity (b : Fin 3 → ℝ) :
    localMaximizer b = fieldDensity (unitField b) := by
  unfold localMaximizer fieldDensity unitField
  dsimp only
  split_ifs with h
  · congr 2
    rw [Fin.sum_univ_three]
    simp [pauliAxis, singlePauli]
  · push_cast
    rfl

private def unsignedEnergy {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}
    (O : Matrix (I → Bool) (I → Bool) ℂ) (r : Fin q → I → Matrix Bool Bool ℂ) : ℝ :=
  signAverage q fun σ => |effectProb O (productPath 1 r σ)|

private def pathEnergy {n q : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ)
    (u : Fin q × Fin n → Site) : ℝ :=
  unsignedEnergy (I := Fin n) (q := q+1) (homogeneousSlice (q+1) H)
    (completedReplicas H (fun s j => haarQubit (u (s,j))))

private lemma cont_unsigned_energy {I X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X] {q : ℕ}
    (O : Matrix (I → Bool) (I → Bool) ℂ)
    (rho : X → Fin q → I → Matrix Bool Bool ℂ) (h : ∀ s i, Continuous (fun x => rho x s i)) :
    Continuous (fun x => unsignedEnergy O (rho x)) := by
  unfold unsignedEnergy signAverage
  apply Continuous.div_const
  refine continuous_finsetSum Finset.univ fun σ _ => ?_
  exact (cont_effectProb O (fun x => productPath 1 (rho x) σ) (cont_productPath rho h σ)).abs

private abbrev HaarInputs (n q : ℕ) := Fin q × Fin n → Site
private abbrev FieldInputs (n : ℕ) := Fin n → Fin 3 → ℝ

private def fieldFromHaar {n q : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ)
    (u : HaarInputs n q) (i : Fin n) (p : Fin 3) : ℝ :=
  unitField (localBeta H (fun s j => haarQubit (u (s,j))) i) p

private lemma fieldFromHaar_measurable {n q : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ) :
    Measurable (fieldFromHaar (q := q) H) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro p
  have h : Measurable (fun (u : HaarInputs n q) => localBeta H (fun s j => haarQubit (u (s,j))) i) :=
    measurable_pi_lambda _ (fun a => (cont_localBeta (q := q) H i a).measurable)
  exact (measurable_unitField p).comp h

private def replicaFromFields {n q : ℕ} (x : HaarInputs n q × FieldInputs n) (s : Fin (q+1)) (i : Fin n) :
    Matrix Bool Bool ℂ :=
  if hs : s.val < q then haarQubit (x.1 (⟨s.val,hs⟩,i)) else fieldDensity (x.2 i)

private lemma replicaFromFields_cont {n q : ℕ} (s : Fin (q+1)) (i : Fin n) :
    Continuous (fun x : HaarInputs n q × FieldInputs n => replicaFromFields x s i) := by
  by_cases h : s.val < q
  · simp only [replicaFromFields, dif_pos h]
    exact haarQubit_continuous.comp ((continuous_apply ((⟨s.val,h⟩ : Fin q),i)).comp
      (continuous_fst : Continuous (Prod.fst : HaarInputs n q × FieldInputs n → HaarInputs n q)))
  · simp only [replicaFromFields, dif_neg h]
    exact cont_fieldDensity.comp ((continuous_apply i).comp
      (continuous_snd : Continuous (Prod.snd : HaarInputs n q × FieldInputs n → FieldInputs n)))

private def energyFromFields {n q : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ)
    (x : HaarInputs n q × FieldInputs n) : ℝ :=
  unsignedEnergy (I := Fin n) (q := q + 1) (homogeneousSlice (q+1) H) (replicaFromFields x)

set_option maxHeartbeats 1600000 in
private lemma energyFromFields_cont {n q : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ) :
    Continuous (energyFromFields (q := q) H) := by
  unfold energyFromFields
  exact cont_unsigned_energy (I := Fin n) (X := HaarInputs n q × FieldInputs n) (q := q+1)
    (homogeneousSlice (q+1) H) (@replicaFromFields n q) (@replicaFromFields_cont n q)

private lemma pathEnergy_fromFields {n q : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ)
    (u : HaarInputs n q) : pathEnergy H u = energyFromFields H (u, fieldFromHaar H u) := by
  have he : completedReplicas H (fun s j => haarQubit (u (s,j))) =
      replicaFromFields (u, fieldFromHaar H u) := by
    funext s i
    by_cases hs : s.val < q
    · simp only [completedReplicas, replicaFromFields, dif_pos hs]
    · simp only [completedReplicas, replicaFromFields, dif_neg hs]
      exact localMaximizer_fieldDensity _
  exact congrArg (unsignedEnergy (I := Fin n) (q := q+1) (homogeneousSlice (q+1) H)) he

private lemma integrable_compact_composition {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [BorelSpace Y] (μ : Measure X) [IsFiniteMeasure μ] {f : X → Y}
    (hf : Measurable f) (g : Y → ℝ) (hg : Continuous g) (K : Set Y) (hK : IsCompact K)
    (hmem : ∀ᵐ x ∂μ, f x ∈ K) : Integrable (g ∘ f) μ := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hg.norm.continuousOn
  refine Integrable.of_bound (hg.measurable.comp hf).aestronglyMeasurable C ?_
  filter_upwards [hmem] with u hu
  exact hC (Set.mem_image_of_mem _ hu)

private lemma pathEnergy_integrable {n q : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ) :
    Integrable (pathEnergy H) (haarProductLaw (Fin q × Fin n)) := by
  let K : Set Site := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)
  let A : Set (HaarInputs n q) := Set.univ.pi (fun _ => K)
  let D : Set (FieldInputs n) := Set.univ.pi (fun _ => Set.univ.pi (fun _ => Icc (-1 : ℝ) 1))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hAcompact : IsCompact A := isCompact_univ_pi (fun _ => hK)
  have hDcompact : IsCompact D := isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  have hcompact : IsCompact (A ×ˢ D) := hAcompact.prod hDcompact
  have hk : ∀ᵐ u ∂qubitHaarParameters, u ∈ K := by
    unfold qubitHaarParameters K
    rw [Measure.prod_restrict]
    apply Measure.ae_smul_measure _ (ENNReal.ofReal (1 / (4 * Real.pi)))
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hA : ∀ᵐ u ∂haarProductLaw (Fin q × Fin n), u ∈ A := by
    unfold A haarProductLaw
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, ae_all_iff]
    exact fun j => (measurePreserving_eval (fun _ : Fin q × Fin n => qubitHaarParameters) j).quasiMeasurePreserving.ae hk
  have hD (u : HaarInputs n q) : fieldFromHaar H u ∈ D := by
    simp only [D, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact fun i p => abs_le.mp (abs_unitField _ _)
  let f : HaarInputs n q → HaarInputs n q × FieldInputs n := fun u => (u, fieldFromHaar H u)
  have hm : Measurable f := measurable_id.prodMk (fieldFromHaar_measurable H)
  have ha : ∀ᵐ u ∂haarProductLaw (Fin q × Fin n), f u ∈ A ×ˢ D := hA.mono (fun u hu => ⟨hu,hD u⟩)
  letI := haar_product_probability (Fin q × Fin n)
  rw [show pathEnergy H = energyFromFields H ∘ f from funext (pathEnergy_fromFields H)]
  exact integrable_compact_composition _ hm _ (energyFromFields_cont H) _ hcompact ha


private lemma coeff_integrable {n q : ℕ} (c : Words (Fin n) q → ℝ) :
    Integrable (fun u : Fin q × Fin n → Site => |poly c (fun s i => u (s,i))|)
      (haarProductLaw (Fin q × Fin n)) := by
  letI := haar_product_probability (Fin q × Fin n)
  have hc : Continuous (fun u : Fin q × Fin n → Site => poly c (fun s i => u (s,i))) :=
    (continuous_poly c).comp (continuous_pi fun s => continuous_pi fun i => continuous_apply (s,i))
  refine Integrable.of_bound hc.abs.aestronglyMeasurable (∑ w, |c w|) (Eventually.of_forall fun x => ?_)
  simpa using abs_poly_le c (fun s i => x (s,i))

private lemma influence_integral {n q : ℕ}
    (L : ∀ (n : ℕ) (a : Fin n → ℝ), Real.sqrt (∑ i, a i ^ 2) / Real.sqrt 2 ≤
      signAverage n (fun σ => |∑ i, a i * rademacherValue (σ i)|))
    (H : Matrix (Qubits n) (Qubits n) ℂ) (i : Fin n) (p : Fin 3) :
    ((1 / Real.sqrt 6) ^ q * Real.sqrt (q.factorial : ℝ)) *
        Real.sqrt (∑ P ∈ deletedWords (q := q) i p, coefficient H P ^ 2) ≤
      ∫ u : Fin q × Fin n → Site, |poly (deletedCoeff H i p) (fun s j => u (s,j))|
        ∂haarProductLaw (Fin q × Fin n) := by
  have hh := poly_khintchine L q (deletedCoeff (q := q) H i p)
  rw [deletedCoeff_sq, Real.sqrt_mul (by positivity : 0 ≤ (q.factorial : ℝ)), ← mul_assoc] at hh
  have hi : (∫ u : Fin q × Fin n → Site, |poly (deletedCoeff H i p) (fun s j => u (s,j))|
      ∂haarProductLaw (Fin q × Fin n)) = ∫ x, |poly (deletedCoeff H i p) x| ∂rowsLaw (Fin n) q := by
    have h := rows_curry (n := n) (q := q)
    exact ((integral_map h.aemeasurable (continuous_poly (deletedCoeff H i p)).abs.aestronglyMeasurable).symm.trans
      (by rw [h.map_eq]))
  rwa [hi]

private lemma sign_prod_abs {q : ℕ} (σ : Fin q → Bool) : |∏ s, rademacherValue (σ s)| = 1 := by
  rw [Finset.abs_prod]
  simp only [show ∀ b, |rademacherValue b| = 1 from fun b => by cases b <;> simp [rademacherValue],
    Finset.prod_const_one]

private lemma signed_le_unsigned {m : ℕ} (f : (Fin m → Bool) → ℝ) :
    signAverage m (fun σ => (∏ s, rademacherValue (σ s)) * f σ) ≤ signAverage m (fun σ => |f σ|) := by
  unfold signAverage
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun σ _ => ?_
  calc
    _ ≤ |(∏ s, rademacherValue (σ s)) * f σ| := le_abs_self _
    _ = _ := by rw [abs_mul, sign_prod_abs, one_mul]

private lemma signed_le_unsignedEnergy {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (O : Matrix (I → Bool) (I → Bool) ℂ) (r : Fin m → I → Matrix Bool Bool ℂ) :
    (signedTrace O r 1).re ≤ unsignedEnergy O r := by
  unfold unsignedEnergy
  rw [signedTrace_re O r]
  exact signed_le_unsigned (m := m) (fun σ => effectProb O (productPath 1 r σ))

private lemma optimizedSliceMean_eq {n q : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ) :
    optimizedSliceMean (q := q) H = ∫ u, pathEnergy H u ∂haarProductLaw (Fin q × Fin n) := by
  unfold optimizedSliceMean pathEnergy unsignedEnergy
  rfl

private lemma sum_abs_le_sqrt_three (b : Fin 3 → ℝ) :
    (∑ p, |b p|) ≤ Real.sqrt 3 * Real.sqrt (∑ p, b p ^ 2) := by
  simpa [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 3)) (fun _ => 1) (fun p => |b p|)

set_option maxHeartbeats 2500000 in
private lemma pointwise_slice {n q : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ) (u : Fin q × Fin n → Site) :
    (∑ i : Fin n, ∑ p : Fin 3, |poly (deletedCoeff H i p) (fun s j => u (s,j))|) ≤
      (Real.sqrt 3 * ((q+1 : ℕ) : ℝ)^(q+1)) * pathEnergy H u := by
  let rho (s : Fin q) (i : Fin n) := haarQubit (u (s,i))
  let O := homogeneousSlice (q+1) H
  let r := completedReplicas H rho
  let w (i : Fin n) := Real.sqrt (∑ p, localBeta H rho i p ^ 2)
  have hz : ((q+1 : ℕ) : ℝ)^(q+1) * (signedTrace O r 1).re = (q : ℝ)^q * ∑ i, w i :=
    completed_signedTrace H rho (fun _ _ => haarQubit_trace _)
  have hle : (signedTrace O r 1).re ≤ pathEnergy H u :=
    signed_le_unsignedEnergy (I := Fin n) (m := q+1) O r
  simp_rw [deletedCoeff_eval, abs_mul, abs_of_nonneg (show 0 ≤ (q : ℝ)^q by positivity)]
  calc
    _ = (q : ℝ)^q * ∑ i, ∑ p : Fin 3, |localBeta H rho i p| := by
      simp_rw [Finset.mul_sum]
      rfl
    _ ≤ (q : ℝ)^q * ∑ i, Real.sqrt 3 * w i := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => sum_abs_le_sqrt_three _) (by positivity)
    _ = Real.sqrt 3 * (((q+1 : ℕ) : ℝ)^(q+1) * (signedTrace O r 1).re) := by
      rw [hz, ← Finset.mul_sum]; ring
    _ ≤ (Real.sqrt 3 * ((q+1 : ℕ) : ℝ)^(q+1)) * pathEnergy H u := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hle (by positivity)

private lemma sliceConstant_le (q : ℕ) :
    sliceConstant (q+1) * (Real.sqrt 3 * ((q+1 : ℕ) : ℝ)^(q+1)) ≤
      (1 / Real.sqrt 6)^q * Real.sqrt (q.factorial : ℝ) := by
  let x : ℝ := (q+1 : ℕ)
  have hx : 0 < x := by positivity
  have hx1 : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast (show 1 ≤ q+1 by omega)
  have hfac : ((q+1).factorial : ℝ) = x * (q.factorial : ℝ) := by rw [Nat.factorial_succ, Nat.cast_mul]
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hs6 : 0 < Real.sqrt 6 := by positivity
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hsx : Real.sqrt x ≤ x ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hden : 0 < x ^ (x + 3/2 : ℝ) * Real.sqrt 6 ^ (q+1) := by positivity
  unfold sliceConstant
  change Real.sqrt (2 * ((q+1).factorial : ℝ)) / (x ^ (x + 3/2 : ℝ) * Real.sqrt 6 ^ (q+1)) *
    (Real.sqrt 3 * x^(q+1)) ≤ _
  rw [hfac, Real.rpow_add hx, show x ^ x = x ^ (q+1) by exact Real.rpow_natCast x (q+1), pow_succ (Real.sqrt 6),
    div_pow, one_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hrewrite : Real.sqrt (2 * (x * (q.factorial : ℝ))) * (Real.sqrt 3 * x ^ (q + 1)) *
      Real.sqrt 6 ^ q =
      Real.sqrt x * (Real.sqrt (q.factorial : ℝ) * (x^(q+1) * Real.sqrt 6 ^ q * Real.sqrt 6)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul hx.le, ← hs]
    ring
  rw [hrewrite]
  calc
    _ ≤ x ^ (3/2 : ℝ) * (Real.sqrt (q.factorial : ℝ) * (x^(q+1) * Real.sqrt 6 ^ q * Real.sqrt 6)) :=
      mul_le_mul_of_nonneg_right hsx (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
private lemma slice_estimate {n q : ℕ}
    (L : ∀ (n : ℕ) (a : Fin n → ℝ), Real.sqrt (∑ i, a i ^ 2) / Real.sqrt 2 ≤
      signAverage n (fun σ => |∑ i, a i * rademacherValue (σ i)|))
    (H : Matrix (Qubits n) (Qubits n) ℂ) :
    sliceConstant (q+1) * sliceInfluence (q+1) H ≤ optimizedSliceMean (q := q) H := by
  let D := Fin q × Fin n → Site
  let μ := haarProductLaw (Fin q × Fin n)
  let w (i : Fin n) (p : Fin 3) := Real.sqrt (∑ P ∈ deletedWords (q := q) i p, coefficient H P ^ 2)
  let f (i : Fin n) (p : Fin 3) (u : D) := |poly (deletedCoeff H i p) (fun s j => u (s,j))|
  let γ := Real.sqrt 3 * (((q+1 : ℕ) : ℝ) ^ (q+1))
  let δ := (1 / Real.sqrt 6)^q * Real.sqrt (q.factorial : ℝ)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hInt (i : Fin n) (p : Fin 3) : Integrable (f i p) μ := coeff_integrable _
  have hsum (i : Fin n) : Integrable (fun u => ∑ p, f i p u) μ :=
    integrable_finsetSum _ (fun p _ => hInt i p)
  have hupper : (∑ i, ∑ p, ∫ u, f i p u ∂μ) ≤ γ * optimizedSliceMean (q := q) H := by
    calc
      _ = ∑ i, ∫ u, ∑ p, f i p u ∂μ :=
        Finset.sum_congr rfl fun i _ => (integral_finsetSum _ (fun p _ => hInt i p)).symm
      _ = ∫ u, ∑ i, ∑ p, f i p u ∂μ :=
        (integral_finsetSum _ (fun i _ => hsum i)).symm
      _ ≤ ∫ u, γ * pathEnergy H u ∂μ :=
        integral_mono (integrable_finsetSum _ (fun i _ => hsum i))
          ((pathEnergy_integrable H).const_mul γ) (pointwise_slice H)
      _ = _ := (integral_const_mul γ (pathEnergy H)).trans
        (congrArg (fun y => γ * y) (optimizedSliceMean_eq H).symm)
  have hlower : δ * (∑ i, ∑ p, w i p) ≤ ∑ i, ∑ p, ∫ u, f i p u ∂μ := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => influence_integral L H i p
  have hcompat : sliceInfluence (q+1) H = ∑ i, ∑ p, w i p := by
    unfold sliceInfluence w deletedWords
    simp only [Fin.ext_iff, pauliAxis]
  rw [hcompat, ← mul_le_mul_iff_right₀ hγ]
  calc
    _ = (sliceConstant (q+1) * γ) * (∑ i, ∑ p, w i p) := by ring
    _ ≤ δ * (∑ i, ∑ p, w i p) := mul_le_mul_of_nonneg_right (sliceConstant_le q)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    _ ≤ _ := by simpa [mul_comm γ] using hlower.trans hupper

end SliceBridge


-- Finite Rademacher estimate, adapted from the proof of Lemma 2.
namespace SliceRademacher

private def g59a_chi {n : ℕ} (A : Finset (Fin n)) (σ : Fin n → Bool) : ℝ := ∏ i ∈ A, rademacherValue (σ i)

private def g59a_hat {n : ℕ} (f : (Fin n → Bool) → ℝ) (A : Finset (Fin n)) : ℝ :=
  (∑ σ, f σ * g59a_chi A σ) / 2 ^ n

private lemma g59a_rr (b : Bool) : rademacherValue b * rademacherValue b = 1 := by
  cases b <;> simp [rademacherValue]

private lemma g59a_rneg (b : Bool) : rademacherValue (!b) = - rademacherValue b := by
  cases b <;> simp [rademacherValue]

private lemma g59a_compl {n : ℕ} (σ τ : Fin n → Bool) :
    ∑ A : Finset (Fin n), g59a_chi A σ * g59a_chi A τ = if σ = τ then 2 ^ n else 0 := by
  simp only [g59a_chi, ← Finset.prod_mul_distrib]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  by_cases h : σ = τ
  · subst h; simp [g59a_rr]; norm_num
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    revert hi; cases σ i <;> cases τ i <;> simp [rademacherValue]

private lemma g59a_pars {n : ℕ} (f h : (Fin n → Bool) → ℝ) :
    ∑ σ, f σ * h σ = 2 ^ n * ∑ A, g59a_hat f A * g59a_hat h A := by
  unfold g59a_hat
  have e : ∀ A : Finset (Fin n), (∑ σ, f σ * g59a_chi A σ) / 2 ^ n * ((∑ τ, h τ * g59a_chi A τ) / 2 ^ n) =
      (∑ σ, ∑ τ, f σ * h τ * (g59a_chi A σ * g59a_chi A τ)) / (2 ^ n * 2 ^ n) := by
    intro A; rw [div_mul_div_comm, Finset.sum_mul_sum]
    congr 1; refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
  simp only [e, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have e2 : ∀ σ, ∑ A : Finset (Fin n), ∑ τ, f σ * h τ * (g59a_chi A σ * g59a_chi A τ) =
      f σ * h σ * 2 ^ n := by
    intro σ
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, g59a_compl]
    simp
  simp only [e2, ← Finset.sum_mul]
  field_simp

private def g59a_flip {n : ℕ} (i : Fin n) (σ : Fin n → Bool) : Fin n → Bool := Function.update σ i (!σ i)

private lemma g59a_flip_inv {n : ℕ} (i : Fin n) : Function.Involutive (g59a_flip i) := by
  intro σ; funext j
  by_cases h : j = i
  · subst h; simp [g59a_flip]
  · simp [g59a_flip, Function.update_of_ne h]

private lemma g59a_chi_flip {n : ℕ} (A : Finset (Fin n)) (i : Fin n) (σ : Fin n → Bool) :
    g59a_chi A (g59a_flip i σ) = (if i ∈ A then -1 else 1) * g59a_chi A σ := by
  unfold g59a_chi
  by_cases hi : i ∈ A
  · rw [if_pos hi, ← Finset.mul_prod_erase A _ hi, ← Finset.mul_prod_erase A _ hi]
    have : ∏ x ∈ A.erase i, rademacherValue (g59a_flip i σ x) = ∏ x ∈ A.erase i, rademacherValue (σ x) :=
      Finset.prod_congr rfl fun j hj => by
        rw [g59a_flip, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this, g59a_flip, Function.update_self, g59a_rneg]; ring
  · rw [if_neg hi, one_mul]
    exact Finset.prod_congr rfl fun j hj => by
      rw [g59a_flip, Function.update_of_ne (fun h : j = i => hi (h ▸ hj))]

private lemma g59a_hat_flip {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) (A : Finset (Fin n)) :
    g59a_hat (fun σ => f (g59a_flip i σ)) A = (if i ∈ A then -1 else 1) * g59a_hat f A := by
  unfold g59a_hat
  have : ∑ σ, f (g59a_flip i σ) * g59a_chi A σ = ∑ σ, f σ * g59a_chi A (g59a_flip i σ) :=
    Fintype.sum_equiv (g59a_flip_inv i).toPerm _ _ fun σ => by
      simp [Function.Involutive.coe_toPerm, g59a_flip_inv i σ]
  rw [this]
  simp only [g59a_chi_flip, mul_div_assoc', Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun σ _ => by ring

private def g59a_neg {n : ℕ} (σ : Fin n → Bool) : Fin n → Bool := fun j => !σ j

private lemma g59a_neg_inv {n : ℕ} : Function.Involutive (g59a_neg (n := n)) := by
  intro σ; funext j; simp [g59a_neg]

private lemma g59a_card_sum {n : ℕ} (A : Finset (Fin n)) :
    ∑ i : Fin n, (if i ∈ A then (-1 : ℝ) else 1) = n - 2 * A.card := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  have hc : (Finset.univ.filter fun i => i ∉ A) = Aᶜ := by ext; simp
  rw [hc, Finset.card_compl, Fintype.card_fin]
  simp only [nsmul_eq_mul]
  rw [Nat.cast_sub (by simpa using A.card_le_univ)]; ring

private def g59a_S {n : ℕ} (a : Fin n → ℝ) (σ : Fin n → Bool) : ℝ := ∑ i, a i * rademacherValue (σ i)

private lemma g59a_hat_single {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    g59a_hat (fun σ => |g59a_S a σ|) {i} = 0 := by
  unfold g59a_hat
  have hX : ∑ σ, |g59a_S a σ| * g59a_chi {i} σ = ∑ σ, |g59a_S a σ| * (- g59a_chi {i} σ) := by
    refine Fintype.sum_equiv (g59a_neg_inv (n := n)).toPerm _ _ fun σ => ?_
    simp only [Function.Involutive.coe_toPerm, g59a_chi, Finset.prod_singleton, g59a_S, g59a_neg,
      g59a_rneg]
    rw [show ∑ j, a j * -rademacherValue (σ j) = -∑ j, a j * rademacherValue (σ j) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring, abs_neg]
    simp only [neg_neg]
  have : ∑ σ, |g59a_S a σ| * g59a_chi {i} σ = 0 := by
    simp only [mul_neg, Finset.sum_neg_distrib] at hX; linarith
  rw [this, zero_div]

private lemma g59a_rr_sum {n : ℕ} (i j : Fin n) :
    ∑ σ : Fin n → Bool, rademacherValue (σ i) * rademacherValue (σ j) = if i = j then 2 ^ n else 0 := by
  by_cases h : i = j
  · subst h; simp [g59a_rr]
  · rw [if_neg h]
    have hX : ∑ σ : Fin n → Bool, rademacherValue (σ i) * rademacherValue (σ j) =
        ∑ σ : Fin n → Bool, -(rademacherValue (σ i) * rademacherValue (σ j)) := by
      refine Fintype.sum_equiv (g59a_flip_inv i).toPerm _ _ fun σ => ?_
      simp only [Function.Involutive.coe_toPerm, g59a_flip, Function.update_self,
        Function.update_of_ne (Ne.symm h), g59a_rneg]
      ring
    rw [Finset.sum_neg_distrib] at hX; linarith

private lemma g59a_sq_sum {n : ℕ} (a : Fin n → ℝ) :
    ∑ σ, |g59a_S a σ| * |g59a_S a σ| = 2 ^ n * ∑ i, a i ^ 2 := by
  simp only [← abs_mul, abs_mul_self]
  simp only [g59a_S, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have : ∀ i j, ∑ σ : Fin n → Bool, a i * rademacherValue (σ i) * (a j * rademacherValue (σ j)) =
      a i * a j * (if i = j then 2 ^ n else 0) := by
    intro i j; rw [← g59a_rr_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [Finset.sum_congr rfl fun i _ => (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun j _ => this i j))]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma g59a_S_flip {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (σ : Fin n → Bool) :
    g59a_S a (g59a_flip i σ) = g59a_S a σ - 2 * a i * rademacherValue (σ i) := by
  unfold g59a_S
  have : ∀ j, a j * rademacherValue (g59a_flip i σ j) =
      a j * rademacherValue (σ j) - (if j = i then 2 * a i * rademacherValue (σ i) else 0) := by
    intro j
    by_cases h : j = i
    · subst h; simp [g59a_flip, g59a_rneg]; ring
    · simp [g59a_flip, Function.update_of_ne h, h]
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma g59a_tri {n : ℕ} (a : Fin n → ℝ) (σ : Fin n → Bool) :
    ((n : ℝ) - 2) * |g59a_S a σ| ≤ ∑ i, |g59a_S a (g59a_flip i σ)| := by
  have hs : ∑ i, g59a_S a (g59a_flip i σ) = ((n : ℝ) - 2) * g59a_S a σ := by
    simp only [g59a_S_flip, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [show ∑ i, 2 * a i * rademacherValue (σ i) = 2 * g59a_S a σ by
      rw [g59a_S, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
    ring
  calc ((n : ℝ) - 2) * |g59a_S a σ| ≤ |((n : ℝ) - 2)| * |g59a_S a σ| :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    _ = |∑ i, g59a_S a (g59a_flip i σ)| := by rw [hs, abs_mul]
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _

private theorem g59a_khintchine (n : ℕ) (a : Fin n → ℝ) :
    let rms := Real.sqrt (∑ i, a i ^ 2)
    let avg := signAverage n (fun sigma => |∑ i, a i * rademacherValue (sigma i)|)
    rms / Real.sqrt 2 ≤ avg ∧ avg ≤ rms := by
  intro rms avg
  set g : (Fin n → Bool) → ℝ := fun σ => |g59a_S a σ| with hg
  set w : Finset (Fin n) → ℝ := fun A => g59a_hat g A * g59a_hat g A with hw
  have hw0 : ∀ A, 0 ≤ w A := fun A => mul_self_nonneg _
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have havg : avg = g59a_hat g ∅ := by
    simp only [avg, signAverage, g59a_hat, g59a_chi, Finset.prod_empty, mul_one]; rfl
  have hsum : ∑ i, a i ^ 2 = ∑ A, w A := by
    have := g59a_pars g g
    rw [show (∑ σ, g σ * g σ) = 2 ^ n * ∑ i, a i ^ 2 from g59a_sq_sum a] at this
    exact mul_left_cancel₀ h2n.ne' this
  have hpar_i : ∀ i, ∑ σ, g σ * g (g59a_flip i σ) =
      2 ^ n * ∑ A, (if i ∈ A then -1 else 1) * w A := by
    intro i
    rw [g59a_pars g (fun σ => g (g59a_flip i σ))]
    simp only [g59a_hat_flip, hw]
    congr 1; exact Finset.sum_congr rfl fun A _ => by ring
  have htri : ((n : ℝ) - 2) * ∑ σ, g σ * g σ ≤ ∑ i, ∑ σ, g σ * g (g59a_flip i σ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (g59a_tri a σ) (abs_nonneg (g59a_S a σ))
    simp only [hg]; nlinarith
  simp only [hpar_i] at htri
  rw [g59a_pars g g] at htri
  rw [← Finset.mul_sum, Finset.sum_comm] at htri
  simp only [← Finset.sum_mul, g59a_card_sum] at htri
  have htri' : ((n : ℝ) - 2) * ∑ A, w A ≤ ∑ A, ((n : ℝ) - 2 * A.card) * w A := by
    have : 2 ^ n * (((n : ℝ) - 2) * ∑ A, w A) ≤ 2 ^ n * ∑ A, ((n : ℝ) - 2 * A.card) * w A := by
      simp only [hw]; linarith
    exact le_of_mul_le_mul_left this h2n
  have hterm : ∀ A : Finset (Fin n), (2 - (A.card : ℝ)) * w A ≤ if A = ∅ then 2 * w A else 0 := by
    intro A
    by_cases h0 : A = ∅
    · subst h0; simp
    · rw [if_neg h0]
      by_cases h1 : A.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        simp [hw, g59a_hat_single a i, hg]
      · have : 2 ≤ A.card := by
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0); omega
        have : (2 : ℝ) ≤ A.card := by exact_mod_cast this
        nlinarith [hw0 A]
  have hb : ∑ A : Finset (Fin n), (2 - (A.card : ℝ)) * w A ≤ 2 * w ∅ := by
    calc _ ≤ ∑ A : Finset (Fin n), (if A = ∅ then 2 * w A else 0) := Finset.sum_le_sum fun A _ => hterm A
      _ = 2 * w ∅ := by rw [Finset.sum_ite_eq']; simp
  have hkey : ∑ A, w A ≤ 2 * w ∅ := by
    have e : ∑ A : Finset (Fin n), w A = ∑ A : Finset (Fin n), (2 - (A.card : ℝ)) * w A -
        (1 / 2) * (∑ A, ((n : ℝ) - 2 * A.card) * w A - ((n : ℝ) - 2) * ∑ A, w A) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun A _ => by ring
    rw [e]; linarith
  have hsingle : w ∅ ≤ ∑ A, w A := Finset.single_le_sum (fun A _ => hw0 A) (Finset.mem_univ _)
  have havg0 : 0 ≤ avg := by
    simp only [avg, signAverage]; exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) h2n.le
  have hw_avg : w ∅ = avg ^ 2 := by rw [havg, sq]
  have hrms : rms = Real.sqrt (∑ A, w A) := by simp only [rms]; rw [hsum]
  constructor
  · rw [div_le_iff₀ (by positivity), hrms]
    calc Real.sqrt (∑ A, w A) ≤ Real.sqrt (2 * avg ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = avg * Real.sqrt 2 := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq havg0, mul_comm]
  · rw [hrms]; exact Real.le_sqrt_of_sq_le (by linarith)

end SliceRademacher


/-- The expected absolute energy of the locally optimized homogeneous slice. -/
theorem solution (n k de q : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hde : 1 ≤ de) (hden : de ≤ n) (ce : ℝ) (hce : 1 ≤ ce)
    (H : Matrix (Qubits n) (Qubits n) ℂ) (hH : H.IsHermitian) (hloc : IsLocal k H)
    (hexp : HasExpansion H ce de)
    (hq : bestDegree H k (expansionExponent de) = q + 1) :
    sliceConstant (q + 1) * sliceInfluence (q + 1) H ≤ optimizedSliceMean (q := q) H :=
  SliceBridge.slice_estimate (fun m a => (SliceRademacher.g59a_khintchine m a).1) H
