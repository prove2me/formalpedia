-- Prove2me | solution 1 for MatroidSensOracle.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:58:54.958422+00:00
-- url     : https://prove2.me/submissions/ef3d6433-7874-4ad1-a234-c7abd5a5c1a9

import Mathlib
import Definitions.hex_9e.hex_09.Def_MatroidSensOracle_LinearMatroid

set_option autoImplicit false

open MatroidSensOracle

namespace P2M_68f37713

open Finset

variable {F : Type} [Field F]

lemma exists_dual {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module F V]
    (v : ι → V) (hv : LinearIndependent F v) :
    ∃ g : V →ₗ[F] (ι → F), ∀ i, g (v i) = Pi.single i 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination F v)
    (LinearMap.ker_eq_bot.mpr hv.fintypeLinearCombination_injective)
  refine ⟨g, fun i => ?_⟩
  have := congrArg (fun φ => φ (Pi.single i 1)) hg
  simpa [Fintype.linearCombination_apply_single] using this

lemma exists_choice {ι κ V : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [AddCommGroup V]
    [Module F V] (f : V [⋀^ι]→ₗ[F] F) (w : ι → κ → V) (h : f (fun i => ∑ j, w i j) ≠ 0) :
    ∃ φ : ι → κ, LinearIndependent F (fun i => w i (φ i)) := by
  have hsum : f (fun i => ∑ j, w i j) = ∑ r : ι → κ, f (fun i => w i (r i)) :=
    f.toMultilinearMap.map_sum w
  rw [hsum] at h
  obtain ⟨φ, -, hφ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨φ, by by_contra hd; exact hφ (f.map_linearDependent _ hd)⟩

lemma det_dual_ne_zero {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module F V]
    (v : ι → V) (g : V →ₗ[F] (ι → F)) (hg : ∀ i, g (v i) = Pi.single i 1) :
    (Matrix.detRowAlternating.compLinearMap g) v = 1 := by
  rw [AlternatingMap.compLinearMap_apply]
  have : (fun i => g (v i)) = (1 : Matrix ι ι F) := by
    ext i j
    simp [hg i, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [this]
  exact Matrix.det_one

lemma part2 {N m : ℕ} (A : Matrix (Fin N) (Fin m) F) (k : ℕ) (S : Finset (Fin m))
    (D : Fin k → Fin m → F) (h : ColIndep (unionRep A D) S) : UnionIndep A k S := by
  classical
  let v : S → (Fin k × Fin N → F) := fun e => fun p => unionRep A D p e
  have hv : LinearIndependent F v := h
  obtain ⟨g, hg⟩ := exists_dual v hv
  let f := (Matrix.detRowAlternating).compLinearMap g
  have hf : f v ≠ 0 := by
    rw [det_dual_ne_zero v g hg]; exact one_ne_zero
  let blk : Fin k → (Fin N → F) →ₗ[F] (Fin k × Fin N → F) := fun i =>
    { toFun := fun a p => if p.1 = i then a p.2 else 0
      map_add' := by intro a b; ext p; by_cases hp : p.1 = i <;> simp [hp]
      map_smul' := by intro c a; ext p; by_cases hp : p.1 = i <;> simp [hp] }
  let w : S → Fin k → (Fin k × Fin N → F) := fun e i => blk i (D i e • fun r => A r e)
  have hvw : v = fun e => ∑ i, w e i := by
    ext e p
    simp [v, w, blk, unionRep, Finset.sum_apply, mul_comm]
  rw [hvw] at hf
  obtain ⟨φ, hφ⟩ := exists_choice f w hf
  refine ⟨fun i => (univ.filter fun e : S => φ e = i).map (Function.Embedding.subtype _),
    ?_, ?_, ?_⟩
  · intro i
    let T := (univ.filter fun e : S => φ e = i).map (Function.Embedding.subtype _)
    have memT : ∀ x : T, ∃ e : S, φ e = i ∧ (e : Fin m) = x := by
      intro x
      obtain ⟨e, he, hex⟩ := Finset.mem_map.mp x.2
      exact ⟨e, (Finset.mem_filter.mp he).2, hex⟩
    let emb : T → S := fun x => (memT x).choose
    have hemb1 : ∀ x, φ (emb x) = i := fun x => (memT x).choose_spec.1
    have hemb2 : ∀ x, ((emb x : S) : Fin m) = x := fun x => (memT x).choose_spec.2
    have hinj : Function.Injective emb := by
      intro x y hxy
      apply Subtype.ext
      rw [← hemb2 x, ← hemb2 y, hxy]
    have h1 := hφ.comp emb hinj
    have hfun : ((fun e => w e (φ e)) ∘ emb) = (fun x : T => blk i (D i x • fun r => A r x)) := by
      ext x : 1
      simp only [Function.comp, w]
      rw [hemb1 x, hemb2 x]
    have h2 : LinearIndependent F (fun x : T => blk i (D i x • fun r => A r x)) := hfun ▸ h1
    have h3 : LinearIndependent F (fun x : T => D i x • fun r => A r (x : Fin m)) :=
      LinearIndependent.of_comp (blk i) h2
    have hD : ∀ x : T, D i x ≠ 0 := by
      intro x hx
      have := h3.ne_zero x
      simp [hx] at this
    have h4 := h3.units_smul (fun x => (Units.mk0 (D i x) (hD x))⁻¹)
    have hfun2 : ((fun x : T => (Units.mk0 (D i x) (hD x))⁻¹) • fun x : T => D i x • fun r => A r (x : Fin m))
        = (fun x : T => fun r => A r (x : Fin m)) := by
      ext x r
      simp only [Pi.smul_apply', Pi.smul_apply, smul_eq_mul]
      rw [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul,
        inv_mul_cancel_left₀ (hD x)]
    show LinearIndependent F (fun x : T => fun r => A r (x : Fin m))
    exact hfun2 ▸ h4
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_map] at hxi hxj
    obtain ⟨e, he, rfl⟩ := hxi
    obtain ⟨e', he', hee'⟩ := hxj
    have : e' = e := Subtype.ext hee'
    subst this
    exact hij ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp he').2)
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_filter, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨i, e, -, rfl⟩; exact e.2
    · intro hx; exact ⟨φ ⟨x, hx⟩, ⟨x, hx⟩, rfl, rfl⟩

lemma colIndep_iff {ι : Type*} {m : ℕ} (B : Matrix ι (Fin m) F) (T : Finset (Fin m)) :
    ColIndep B T ↔ ∀ c : Fin m → F, (∀ r, ∑ e ∈ T, c e * B r e = 0) → ∀ e ∈ T, c e = 0 := by
  classical
  unfold ColIndep
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c hc e he
    have := h (fun x => c x) (by
      ext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_coe_sort T (fun x => c x * B r x)]
      exact hc r)
    exact this ⟨e, he⟩
  · intro h c hc e
    have := h (fun x => if hx : x ∈ T then c ⟨x, hx⟩ else 0) (by
      intro r
      have := congrFun hc r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [← Finset.sum_coe_sort T]
      simpa using this) e.1 e.2
    simpa using this

lemma indep0 {N m : ℕ} (A : Matrix (Fin N) (Fin m) F) (k : ℕ) (S : Finset (Fin m))
    (Q : Fin k → Finset (Fin m)) (hQ : ∀ i, ColIndep A (Q i))
    (hU : univ.biUnion Q = S) :
    ColIndep (unionRep A (fun i e => if e ∈ Q i then 1 else 0)) S := by
  classical
  rw [colIndep_iff]
  intro c hc e he
  rw [← hU] at he
  obtain ⟨i, -, hei⟩ := Finset.mem_biUnion.mp he
  have hQS : Q i ⊆ S := hU ▸ Finset.subset_biUnion_of_mem Q (Finset.mem_univ i)
  refine (colIndep_iff A (Q i)).mp (hQ i) c (fun r => ?_) e hei
  have h1 := hc (i, r)
  simp only [unionRep] at h1
  rw [← h1]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [Finset.mem_filter]
  constructor
  · intro hx; exact ⟨hQS hx, hx⟩
  · intro hx; exact hx.2

lemma totalDegree_det_le {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ F))
    (h : ∀ i j, (M i j).totalDegree ≤ 1) : M.det.totalDegree ≤ Fintype.card ι := by
  rw [Matrix.det_apply']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro τ _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [← map_intCast (MvPolynomial.C : F →+* MvPolynomial σ F), MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (M (τ i) i).totalDegree ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card ι := by simp

lemma count_bound {N m k : ℕ} [Fintype F] (A : Matrix (Fin N) (Fin m) F) (S : Finset (Fin m))
    (D₀ : Fin k → Fin m → F) (h0 : ColIndep (unionRep A D₀) S)
    [DecidablePred fun D : Fin k → Fin m → F => ¬ ColIndep (unionRep A D) S] :
    ((univ.filter fun D : Fin k → Fin m → F => ¬ ColIndep (unionRep A D) S).card : ℚ≥0)
      / (Fintype.card F ^ (k * m) : ℚ≥0) ≤ S.card / Fintype.card F := by
  classical
  let v : (Fin k → Fin m → F) → S → (Fin k × Fin N → F) := fun D e p => unionRep A D p e
  obtain ⟨g, hg⟩ := exists_dual (v D₀) h0
  let eqv := finProdFinEquiv (m := k) (n := m)
  let M : Matrix S S (MvPolynomial (Fin (k * m)) F) := Matrix.of fun e e' =>
    ∑ p : Fin k × Fin N, MvPolynomial.C (A p.2 e * g (Pi.single p 1) e') *
      MvPolynomial.X (eqv (p.1, e.1))
  let P := M.det
  let xD : (Fin k → Fin m → F) → Fin (k * m) → F := fun D j => D (eqv.symm j).1 (eqv.symm j).2
  have heval : ∀ D, MvPolynomial.eval (xD D) P = (Matrix.of fun e e' => g (v D e) e').det := by
    intro D
    rw [RingHom.map_det]
    congr 1
    ext e e'
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M]
    rw [map_sum]
    simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hv : v D e = ∑ p, (v D e p) • (Pi.single p 1 : Fin k × Fin N → F) := by
      ext q; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro p _
    simp only [xD, v, unionRep, Equiv.symm_apply_apply]
    ring
  have hP0 : MvPolynomial.eval (xD D₀) P = 1 := by
    rw [heval]
    have : (Matrix.of fun e e' => g (v D₀ e) e') = 1 := by
      ext e e'; simp [hg e, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, Matrix.det_one]
  have hPne : P ≠ 0 := by
    intro h; rw [h, map_zero] at hP0; exact zero_ne_one hP0
  have hdeg : P.totalDegree ≤ S.card := by
    have := totalDegree_det_le M (fun e e' => by
      apply MvPolynomial.totalDegree_finsetSum_le
      intro p _
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    simpa using this
  have hsub : ∀ D, ¬ ColIndep (unionRep A D) S → MvPolynomial.eval (xD D) P = 0 := by
    intro D hD
    by_contra hne
    rw [heval] at hne
    apply hD
    have hrows := Matrix.linearIndependent_rows_of_det_ne_zero hne
    exact LinearIndependent.of_comp g hrows
  have hSZ := MvPolynomial.schwartz_zippel_totalDegree hPne (univ : Finset F)
  have hcard : (univ.filter fun D : Fin k → Fin m → F => ¬ ColIndep (unionRep A D) S).card ≤
      ((Fintype.piFinset fun _ : Fin (k * m) => (univ : Finset F)).filter
        fun f => MvPolynomial.eval f P = 0).card := by
    apply Finset.card_le_card_of_injOn xD
    · intro D hD
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hD
      simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_univ, implies_true, true_and,
        Set.mem_ofPred_eq]
      exact hsub D hD
    · intro D _ D' _ hDD'
      funext i e
      have := congrFun hDD' (eqv (i, e))
      simpa [xD] using this
  rw [Finset.card_univ] at hSZ
  calc ((univ.filter fun D : Fin k → Fin m → F => ¬ ColIndep (unionRep A D) S).card : ℚ≥0)
      / (Fintype.card F ^ (k * m) : ℚ≥0)
      ≤ (((Fintype.piFinset fun _ : Fin (k * m) => (univ : Finset F)).filter
        fun f => MvPolynomial.eval f P = 0).card : ℚ≥0) / (Fintype.card F ^ (k * m) : ℚ≥0) := by
        gcongr
    _ ≤ P.totalDegree / Fintype.card F := hSZ
    _ ≤ S.card / Fintype.card F := by
        gcongr

open Classical in
lemma part1 [Fintype F] [DecidableEq F] {N m : ℕ}
    (A : Matrix (Fin N) (Fin m) F) (k : ℕ) (S : Finset (Fin m)) (hS : UnionIndep A k S) :
    1 - (S.card : ℝ) / Fintype.card F ≤
        ((Finset.univ.filter fun D : Fin k → Fin m → F => ColIndep (unionRep A D) S).card : ℝ) /
          Fintype.card (Fin k → Fin m → F) := by
  obtain ⟨Q, hQ, -, hU⟩ := hS
  have h0 := indep0 A k S Q hQ hU
  have hcb := count_bound A S _ h0
  have hcbR := (NNRat.cast_le (K := ℝ)).mpr hcb
  push_cast at hcbR
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin k → Fin m → F))) (fun D : Fin k → Fin m → F => ColIndep (unionRep A D) S)
  have hT : Fintype.card (Fin k → Fin m → F) = Fintype.card F ^ (k * m) := by
    simp [← pow_mul, mul_comm]
  rw [Finset.card_univ, hT] at hsplit
  rw [hT]
  push_cast
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hqn : (0 : ℝ) < (Fintype.card F : ℝ) ^ (k * m) := by positivity
  have hsplitR : ((univ.filter fun D : Fin k → Fin m → F => ColIndep (unionRep A D) S).card : ℝ) =
      (Fintype.card F : ℝ) ^ (k * m) -
        ((univ.filter fun D : Fin k → Fin m → F => ¬ ColIndep (unionRep A D) S).card : ℝ) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hsplit
    push_cast at this
    linarith
  rw [hsplitR, sub_div, div_self hqn.ne']
  linarith

end P2M_68f37713

open Classical in
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] {N m : ℕ}
    (A : Matrix (Fin N) (Fin m) F) (k : ℕ) :
    (∀ S : Finset (Fin m), UnionIndep A k S →
      1 - (S.card : ℝ) / Fintype.card F ≤
        ((Finset.univ.filter fun D : Fin k → Fin m → F => ColIndep (unionRep A D) S).card : ℝ) /
          Fintype.card (Fin k → Fin m → F)) ∧
    (∀ S : Finset (Fin m), ¬ UnionIndep A k S →
      ∀ D : Fin k → Fin m → F, ¬ ColIndep (unionRep A D) S) :=
  ⟨fun S hS => P2M_68f37713.part1 A k S hS,
    fun S hS D hD => hS (P2M_68f37713.part2 A k S D hD)⟩

