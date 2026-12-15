-- Prove2me | solution 1 for HolevoCQ.capacity_le_entropy_bound
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T18:25:02.203637+00:00
-- url     : https://prove2.me/submissions/07bb834b-77be-49a3-be4e-4e7ccec4c3d1

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_3e.hex_2c.Def_HolevoCQ_holevoChi
import Definitions.hex_a0.hex_8e.Def_HolevoCQ_blockCap
import Theorems.hex_d0.hex_1f.Thm_QAlgorithms_Papers_Independent_Renew46_P35_cq_identity_and_holevo
import Theorems.hex_45.hex_17.Thm_HolevoCQ_appendix_additivity

open QAlgorithms HolevoCQ
open scoped Matrix Kronecker ComplexOrder

private lemma nonempty_of_isDensityMatrix {D : Type} [Fintype D]
    {ρ : Matrix D D ℂ} (hρ : IsDensityMatrix ρ) : Nonempty D := by
  by_contra h
  have : IsEmpty D := not_nonempty_iff.mp h
  have h0 : ρ.trace = 0 := by simp [Matrix.trace]
  rw [hρ.2] at h0
  exact one_ne_zero h0

private lemma posSemidef_wordState {A D : Type} [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, (S i).PosSemidef) (n : ℕ) (u : Fin n → A) :
    (wordState S n u).PosSemidef := by
  induction n with
  | zero =>
    have h1 : wordState S 0 u = 1 := by
      ext a b
      have hab : a = b := Subsingleton.elim a b
      subst hab
      simp [wordState]
    rw [h1]
    exact Matrix.PosSemidef.one
  | succ n ih =>
    let e : (Fin (n + 1) → D) ≃ D × (Fin n → D) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨x, f⟩ => by ext <;> rfl }
    have hkron : (S (u 0) ⊗ₖ wordState S n (fun i => u i.succ)).PosSemidef :=
      (hS (u 0)).kronecker (ih (fun i => u i.succ))
    have hEq : wordState S (n + 1) u =
        (S (u 0) ⊗ₖ wordState S n (fun i => u i.succ)).submatrix e e := by
      ext a b
      simp [wordState, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e, Fin.prod_univ_succ]
    rw [hEq]
    exact hkron.submatrix e

private lemma trace_wordState {A D : Type} [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, (S i).trace = 1) (n : ℕ) (u : Fin n → A) :
    (wordState S n u).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, wordState, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun l d => S (u l) d d)]
  simp [Matrix.trace] at hS
  simp [hS]

private lemma isDensityMatrix_wordState {A D : Type} [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i)) (n : ℕ) (u : Fin n → A) :
    IsDensityMatrix (wordState S n u) :=
  ⟨posSemidef_wordState S (fun i => (hS i).1) n u,
   trace_wordState S (fun i => (hS i).2) n u⟩

private lemma vnEntropy_submatrix_equiv {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {M : Matrix κ κ ℂ} (hM : M.IsHermitian) :
    vnEntropy (M.submatrix e e) = vnEntropy M := by
  let φ : Matrix κ κ ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun A => A.submatrix e e
      invFun := fun B => B.submatrix e.symm e.symm
      left_inv := fun A => by ext i j; simp
      right_inv := fun B => by ext i j; simp
      map_mul' := fun A B => by
        ext i j
        simp only [Matrix.submatrix_apply, Matrix.mul_apply]
        exact (Equiv.sum_comp e (fun k => A (e i) k * B k (e j))).symm
      map_add' := fun A B => by ext i j; simp
      map_smul' := fun r A => by ext i j; simp
      map_star' := fun A => by
        ext i j
        simp [Matrix.star_eq_conjTranspose] }
  have hcont : Continuous φ := by
    let L : Matrix κ κ ℂ →ₗ[ℝ] Matrix ι ι ℂ :=
      { toFun := φ
        map_add' := fun A B => map_add φ A B
        map_smul' := fun r A => by
          change (r • A).submatrix e e = r • A.submatrix e e
          ext i j; simp }
    exact L.continuous_of_finiteDimensional
  have hMe : (M.submatrix e e).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.eq (e i)) (e j)
  have hf : ContinuousOn (fun x : ℝ => x * Real.logb 2 x) (spectrum ℝ M) := by
    have : Finite (spectrum ℝ M) := by
      rw [hM.spectrum_real_eq_range_eigenvalues]
      exact Set.finite_range _
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_of_discreteTopology
  unfold vnEntropy
  have hcfc : cfc (fun x : ℝ => x * Real.logb 2 x) (M.submatrix e e) =
      (cfc (fun x : ℝ => x * Real.logb 2 x) M).submatrix e e :=
    (StarAlgHomClass.map_cfc (φ := φ) (f := fun x : ℝ => x * Real.logb 2 x) (a := M)
      (hf := hf) (hφ := hcont) (ha := hM) (hφa := hMe)).symm
  rw [hcfc]
  have htr : ((cfc (fun x : ℝ => x * Real.logb 2 x) M).submatrix e e).trace =
      (cfc (fun x : ℝ => x * Real.logb 2 x) M).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e (fun k => cfc (fun x : ℝ => x * Real.logb 2 x) M k k)
  rw [htr]

private lemma trace_cfc_isHermitian {D : Type} [Fintype D] [DecidableEq D]
    {ρ : Matrix D D ℂ} (hρ : ρ.IsHermitian) (f : ℝ → ℝ) :
    (cfc f ρ).trace = ∑ i, (f (hρ.eigenvalues i) : ℂ) := by
  rw [hρ.cfc_eq f]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle]
  have hUU : (star (hρ.eigenvectorUnitary : Matrix D D ℂ)) *
      (hρ.eigenvectorUnitary : Matrix D D ℂ) = 1 :=
    Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  rw [hUU, Matrix.one_mul, Matrix.trace_diagonal]
  simp [Function.comp_def]

private lemma vnEntropy_nonneg_of_density {D : Type} [Fintype D] [DecidableEq D]
    {ρ : Matrix D D ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ vnEntropy ρ := by
  have hρh : ρ.IsHermitian := hρ.1.isHermitian
  unfold vnEntropy
  rw [trace_cfc_isHermitian hρh, Complex.re_sum]
  simp only [Complex.ofReal_re, ← Finset.sum_neg_distrib]
  have htr : ∑ i, hρh.eigenvalues i = 1 := by
    have h1 : (cfc (fun x : ℝ => x) ρ).trace = ∑ i, (hρh.eigenvalues i : ℂ) :=
      trace_cfc_isHermitian hρh (fun x => x)
    rw [cfc_id' ℝ ρ, hρ.2] at h1
    have h2 : ((∑ i, hρh.eigenvalues i : ℝ) : ℂ) = 1 := by
      simpa using h1.symm
    exact_mod_cast h2
  have hnn : ∀ i, 0 ≤ hρh.eigenvalues i := hρ.1.eigenvalues_nonneg
  refine Finset.sum_nonneg fun i _ => ?_
  have hle1 : hρh.eigenvalues i ≤ 1 := by
    calc hρh.eigenvalues i
        ≤ ∑ j, hρh.eigenvalues j :=
          Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
      _ = 1 := htr
  have hlog : Real.logb 2 (hρh.eigenvalues i) ≤ 0 := by
    by_cases hz : hρh.eigenvalues i = 0
    · simp [hz]
    · exact Real.logb_nonpos (by norm_num) (hnn i) hle1
  nlinarith [hnn i, hlog]

private lemma vnEntropy_le_card_div_log2 {D : Type} [Fintype D] [DecidableEq D]
    {ρ : Matrix D D ℂ} (hρ : IsDensityMatrix ρ) :
    vnEntropy ρ ≤ (Fintype.card D : ℝ) / Real.log 2 := by
  have hρh : ρ.IsHermitian := hρ.1.isHermitian
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold vnEntropy
  rw [trace_cfc_isHermitian hρh, Complex.re_sum]
  simp only [Complex.ofReal_re, Real.logb, ← Finset.sum_neg_distrib]
  have hrewrite : (∑ i, -(hρh.eigenvalues i * (Real.log (hρh.eigenvalues i) / Real.log 2))) =
      (∑ i, -(hρh.eigenvalues i * Real.log (hρh.eigenvalues i))) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hrewrite]
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  calc ∑ i, -(hρh.eigenvalues i * Real.log (hρh.eigenvalues i))
      ≤ ∑ _i : D, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hx0 : 0 ≤ hρh.eigenvalues i := hρ.1.eigenvalues_nonneg i
        by_cases hz : hρh.eigenvalues i = 0
        · simp [hz]
        · have hxpos : 0 < hρh.eigenvalues i := lt_of_le_of_ne hx0 (Ne.symm hz)
          have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
          rw [Real.log_inv] at hinv
          have hmul := mul_le_mul_of_nonneg_left hinv hx0
          rw [mul_sub, mul_inv_cancel₀ hz, mul_one] at hmul
          linarith
    _ = (Fintype.card D : ℝ) := by simp

private lemma isDensityMatrix_avgState {A D : Type} [Fintype A] [Fintype D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i))
    (π : A → ℝ) (hπ : π ∈ stdSimplex ℝ A) :
    IsDensityMatrix (avgState S π) := by
  constructor
  · classical
    unfold avgState
    induction (Finset.univ : Finset A) using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | @insert a s has ih =>
      rw [Finset.sum_insert has]
      have h0 : (0 : ℂ) ≤ ((π a : ℝ) : ℂ) := by exact_mod_cast hπ.1 a
      exact ((hS a).1.smul h0).add ih
  · unfold avgState
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, smul_eq_mul, (fun i => (hS i).2), mul_one, ← Complex.ofReal_sum]
    exact_mod_cast hπ.2

private lemma bddAbove_holevoChi {A D : Type} [Fintype A] [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i)) :
    BddAbove (Set.range fun π : stdSimplex ℝ A => holevoChi S π) := by
  refine ⟨(Fintype.card D : ℝ) / Real.log 2, ?_⟩
  rintro _ ⟨⟨π, hπ⟩, rfl⟩
  change holevoChi S π ≤ (Fintype.card D : ℝ) / Real.log 2
  unfold holevoChi
  have h1 : vnEntropy (avgState S π) ≤ (Fintype.card D : ℝ) / Real.log 2 :=
    vnEntropy_le_card_div_log2 (isDensityMatrix_avgState S hS π hπ)
  have h2 : 0 ≤ ∑ i, π i * vnEntropy (S i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hπ.1 i) (vnEntropy_nonneg_of_density (hS i))
  linarith

private lemma nonempty_stdSimplex {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] :
    Nonempty (stdSimplex ℝ A) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine ⟨⟨fun a => if a = a₀ then 1 else 0, ?_, ?_⟩⟩
  · intro a; dsimp only; split_ifs <;> norm_num
  · simp

private lemma sup_holevoChi_wordState {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype D] [DecidableEq D] (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i)) :
    ∀ n : ℕ, (⨆ π : stdSimplex ℝ (Fin n → A), holevoChi (wordState S n) π) =
      (n : ℝ) * ⨆ π : stdSimplex ℝ A, holevoChi S π := by
  intro n
  induction n with
  | zero =>
    have h0 : ∀ π : stdSimplex ℝ (Fin 0 → A), holevoChi (wordState S 0) π = 0 := by
      intro ⟨π, hπ⟩
      have hw : ∀ u : Fin 0 → A, wordState S 0 u = 1 := fun u => by
        ext a b
        have hab : a = b := Subsingleton.elim a b
        subst hab
        simp [wordState]
      have havg : avgState (wordState S 0) π = 1 := by
        unfold avgState
        simp_rw [hw]
        rw [← Finset.sum_smul, ← Complex.ofReal_sum, hπ.2]
        simp
      have hv1 : vnEntropy (1 : Matrix (Fin 0 → D) (Fin 0 → D) ℂ) = 0 := by
        simp [vnEntropy]
      change holevoChi (wordState S 0) π = 0
      unfold holevoChi
      rw [havg, hv1]
      simp [hw, hv1]
    simp [h0]
  | succ n ih =>
    let eA : (Fin (n + 1) → A) ≃ A × (Fin n → A) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨x, f⟩ => by ext <;> rfl }
    let eD : (Fin (n + 1) → D) ≃ D × (Fin n → D) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨x, f⟩ => by ext <;> rfl }
    set S_prod : A × (Fin n → A) → Matrix (D × (Fin n → D)) (D × (Fin n → D)) ℂ :=
      fun p => S p.1 ⊗ₖ wordState S n p.2
    have hword : ∀ u : Fin (n + 1) → A,
        wordState S (n + 1) u = (S_prod (eA u)).submatrix eD eD := by
      intro u
      ext a b
      simp [wordState, S_prod, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, eA, eD,
        Fin.prod_univ_succ]
    have hS_prod : ∀ p, IsDensityMatrix (S_prod p) := fun p =>
      ⟨(hS p.1).1.kronecker (isDensityMatrix_wordState S hS n p.2).1, by
        simp [S_prod, Matrix.trace_kronecker, (hS p.1).2, (isDensityMatrix_wordState S hS n p.2).2]⟩
    have hchi_eq : ∀ π : stdSimplex ℝ (Fin (n + 1) → A),
        ∃ π' : stdSimplex ℝ (A × (Fin n → A)),
          holevoChi (wordState S (n + 1)) π = holevoChi S_prod π' := by
      intro ⟨π, hπ⟩
      let π' : A × (Fin n → A) → ℝ := fun p => π (eA.symm p)
      have hπ' : π' ∈ stdSimplex ℝ (A × (Fin n → A)) :=
        ⟨fun p => hπ.1 _, by
          simpa [π'] using (Equiv.sum_comp eA.symm π).trans hπ.2⟩
      refine ⟨⟨π', hπ'⟩, ?_⟩
      change holevoChi (wordState S (n + 1)) π = holevoChi S_prod π'
      unfold holevoChi
      have havg : avgState (wordState S (n + 1)) π = (avgState S_prod π').submatrix eD eD := by
        ext a b
        simp only [avgState, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.submatrix_apply, hword]
        rw [← Equiv.sum_comp eA (fun p => ((π' p : ℝ) : ℂ) * S_prod p (eD a) (eD b))]
        simp [π']
      rw [havg, vnEntropy_submatrix_equiv eD (isDensityMatrix_avgState S_prod hS_prod π' hπ').1.isHermitian]
      congr 1
      rw [← Equiv.sum_comp eA (fun p => π' p * vnEntropy (S_prod p))]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hword u, vnEntropy_submatrix_equiv eD (hS_prod (eA u)).1.isHermitian]
      simp [π']
    have hchi_eq_rev : ∀ π' : stdSimplex ℝ (A × (Fin n → A)),
        ∃ π : stdSimplex ℝ (Fin (n + 1) → A),
          holevoChi S_prod π' = holevoChi (wordState S (n + 1)) π := by
      intro ⟨π', hπ'⟩
      let π : (Fin (n + 1) → A) → ℝ := fun u => π' (eA u)
      have hπ : π ∈ stdSimplex ℝ (Fin (n + 1) → A) :=
        ⟨fun u => hπ'.1 _, by
          simpa [π] using (Equiv.sum_comp eA π').trans hπ'.2⟩
      refine ⟨⟨π, hπ⟩, ?_⟩
      change holevoChi S_prod π' = holevoChi (wordState S (n + 1)) π
      unfold holevoChi
      have havg : avgState (wordState S (n + 1)) π = (avgState S_prod π').submatrix eD eD := by
        ext a b
        simp only [avgState, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.submatrix_apply, hword]
        rw [← Equiv.sum_comp eA (fun p => ((π' p : ℝ) : ℂ) * S_prod p (eD a) (eD b))]
      rw [havg, vnEntropy_submatrix_equiv eD (isDensityMatrix_avgState S_prod hS_prod π' hπ').1.isHermitian]
      congr 1
      rw [← Equiv.sum_comp eA (fun p => π' p * vnEntropy (S_prod p))]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hword u, vnEntropy_submatrix_equiv eD (hS_prod (eA u)).1.isHermitian]
    have : Nonempty (stdSimplex ℝ (Fin (n + 1) → A)) := nonempty_stdSimplex
    have : Nonempty (stdSimplex ℝ (A × (Fin n → A))) := nonempty_stdSimplex
    have hbdd_n1 := bddAbove_holevoChi (wordState S (n + 1)) (isDensityMatrix_wordState S hS (n + 1))
    have hbdd_prod := bddAbove_holevoChi S_prod hS_prod
    have hsup_eq : (⨆ π : stdSimplex ℝ (Fin (n + 1) → A), holevoChi (wordState S (n + 1)) π) =
        ⨆ π' : stdSimplex ℝ (A × (Fin n → A)), holevoChi S_prod π' := by
      apply le_antisymm
      · refine ciSup_le fun π => ?_
        obtain ⟨π', hEq⟩ := hchi_eq π
        rw [hEq]
        exact le_ciSup hbdd_prod π'
      · refine ciSup_le fun π' => ?_
        obtain ⟨π, hEq⟩ := hchi_eq_rev π'
        rw [hEq]
        exact le_ciSup hbdd_n1 π
    rw [hsup_eq]
    have hadd := HolevoCQ.appendix_additivity S (wordState S n) hS
      (isDensityMatrix_wordState S hS n)
    rw [hadd, ih]
    push_cast
    ring

private lemma blockCap_set_nonempty {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype D] [DecidableEq D] (S : A → Matrix D D ℂ) (n : ℕ) :
    ({v : ℝ | ∃ π ∈ stdSimplex ℝ (Fin n → A), ∃ m : ℕ,
      ∃ X : Fin m → Matrix (Fin n → D) (Fin n → D) ℂ, IsPOVM X ∧
        v = shannonInfo (wordState S n) π X}).Nonempty := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let u₀ : Fin n → A := fun _ => a₀
  let π₀ : (Fin n → A) → ℝ := fun u => if u = u₀ then 1 else 0
  have hπ₀ : π₀ ∈ stdSimplex ℝ (Fin n → A) := by
    refine ⟨fun u => by simp only [π₀]; split_ifs <;> norm_num, ?_⟩
    simp [π₀]
  let X₀ : Fin 1 → Matrix (Fin n → D) (Fin n → D) ℂ := fun _ => 1
  have hX₀ : IsPOVM X₀ := ⟨fun _ => Matrix.PosSemidef.one, by simp [X₀]⟩
  exact ⟨shannonInfo (wordState S n) π₀ X₀, π₀, hπ₀, 1, X₀, hX₀, rfl⟩

theorem solution {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype D] [DecidableEq D] (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i)) :
    ∀ n : ℕ, blockCap S n ≤ n * ⨆ π : stdSimplex ℝ A, holevoChi S π := by
  intro n
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have : Nonempty D := nonempty_of_isDensityMatrix (hS a₀)
  have : Nonempty (Fin n → A) := ⟨fun _ => a₀⟩
  have : Nonempty (Fin n → D) := ⟨fun _ => Classical.arbitrary D⟩
  rw [← sup_holevoChi_wordState S hS n]
  unfold blockCap
  refine csSup_le (blockCap_set_nonempty S n) ?_
  rintro _ ⟨π, hπ, m, X, hX, rfl⟩
  let e : QAlgorithms.Papers.Independent.Dependency50.P07.CQData (Fin n → A) (Fin n → D) :=
    ⟨π, wordState S n⟩
  have he : e.Valid := ⟨hπ.1, hπ.2, isDensityMatrix_wordState S hS n⟩
  have hX' : @IsPOVM (Fin m) (Fin n → D) _ _ (Classical.decEq (Fin n → D)) X := by
    convert hX
  have hholevo :=
    (QAlgorithms.Papers.Independent.Renew46.P35.cq_identity_and_holevo e he).2 m X hX'
  have hchi_eq : QAlgorithms.Papers.Independent.Dependency50.P07.ensembleInformation e =
      holevoChi (wordState S n) π := by
    unfold QAlgorithms.Papers.Independent.Dependency50.P07.ensembleInformation
      QAlgorithms.Papers.Independent.Information100.P27.labelInformation
      QAlgorithms.Papers.Independent.Information100.P27.average
      holevoChi avgState
    congr 1
    · congr 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      congr 2
  have hshannon : shannonInfo (wordState S n) π X ≤ holevoChi (wordState S n) π := by
    rw [← hchi_eq]
    exact hholevo
  have hbdd := bddAbove_holevoChi (wordState S n) (isDensityMatrix_wordState S hS n)
  exact hshannon.trans (le_ciSup hbdd ⟨π, hπ⟩)
