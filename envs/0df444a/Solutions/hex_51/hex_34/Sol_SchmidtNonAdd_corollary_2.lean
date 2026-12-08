-- Prove2me | solution 1 for SchmidtNonAdd.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T17:17:09.429334+00:00
-- url     : https://prove2.me/submissions/652df701-ea72-4344-8785-71fc90ddebed

import Mathlib
import Definitions.hex_97.hex_8d.Def_SchmidtNonAdd_Entanglement
import Theorems.hex_e3.hex_76.Thm_SchmidtNonAdd_corollary_1
import Theorems.hex_78.hex_87.Thm_SchmidtNonAdd_theorem_3

open Filter Topology SchmidtNonAdd
open scoped Matrix ComplexOrder Kronecker

noncomputable section

/-! ### Shared maximally correlated lift helpers -/

private def mcLift {ι : Type*} [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then ρ p.1 q.1 else 0

private def mcVec {ι : Type*} [DecidableEq ι] (v : ι → ℂ) : ι × ι → ℂ :=
  fun p => if p.1 = p.2 then v p.1 else 0

private def mcDiag {ι : Type*} (X : Matrix (ι × ι) (ι × ι) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => X (i, i) (j, j)

private lemma proj_mcVec {ι : Type*} [DecidableEq ι] (v : ι → ℂ) :
    proj (mcVec v) = mcLift (proj v) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases h1 : i = j <;> by_cases h2 : i' = j' <;> simp [proj, mcVec, mcLift, h1, h2]

private lemma mcDiag_mcLift {ι : Type*} [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    mcDiag (mcLift ρ) = ρ := by
  ext i j
  simp [mcDiag, mcLift]

private lemma twirl_mcLift {D : ℕ} (ρ : Matrix (Fin D) (Fin D) ℂ) :
    twirl (mcLift ρ) = mcLift ρ := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases h : i = j ∧ i' = j' <;> simp [twirl, mcLift, h]

private lemma mcDephase_mcLift {D : ℕ} (ρ : Matrix (Fin D) (Fin D) ℂ) :
    mcDephase (mcLift ρ) = mcLift (dephase ρ) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : i' = j'
    · subst h2
      by_cases h3 : i = i'
      · subst h3; simp [mcDephase, mcLift, dephase]
      · simp [mcDephase, mcLift, dephase, Matrix.diagonal, h3]
    · have hne : (i, i) ≠ (i', j') := fun h => h2 (by have := Prod.mk.inj h; exact this.1.symm.trans this.2)
      simp [mcDephase, mcLift, h2, hne]
  · simp [mcDephase, mcLift, h1]

private lemma rank_diagonal_eq_coherenceRankVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) :
    (Matrix.diagonal v).rank = coherenceRankVec v := by
  classical
  let S : Submodule ℂ (ι → ℂ) :=
    { carrier := {y : ι → ℂ | ∀ i, v i = 0 → y i = 0}
      add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
      zero_mem' := fun i _ => rfl
      smul_mem' := fun c x hx i hi => by simp [hx i hi] }
  have hrange' : LinearMap.range (Matrix.diagonal v).mulVecLin = S := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩ i hi
      simp [Matrix.mulVec_diagonal, hi]
    · intro hy
      refine ⟨fun i => if v i = 0 then 0 else y i / v i, ?_⟩
      funext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
      by_cases hi : v i = 0
      · simp [hi, hy i hi]
      · simp [hi, mul_div_cancel₀ _ hi]
  let e : S ≃ₗ[ℂ] (Function.support v → ℂ) :=
    { toFun := fun y i => y.1 i.1
      invFun := fun z => ⟨fun i => if h : v i ≠ 0 then z ⟨i, h⟩ else 0, by
        intro i hi; simp [hi]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun y => by
        ext i
        by_cases h : v i = 0
        · simp [h, y.2 i h]
        · simp [h]
      right_inv := fun z => by
        ext ⟨i, hi⟩
        simp [Function.mem_support.mp hi] }
  letI : Fintype (Function.support v) := Set.Finite.fintype (Set.toFinite _)
  rw [Matrix.rank, hrange', e.finrank_eq, Module.finrank_fintype_fun_eq_card,
    coherenceRankVec, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

private lemma schmidtRank_mcVec {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    schmidtRank (mcVec v) = coherenceRankVec v := by
  have hmat : Matrix.of (fun i j => mcVec v (i, j)) = Matrix.diagonal v := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mcVec]
    · simp [mcVec, Matrix.diagonal, hij]
  rw [schmidtRank, hmat, rank_diagonal_eq_coherenceRankVec]

private lemma schmidtNumber_mcLift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) :
    schmidtNumber (mcLift ρ) = coherenceNumber ρ := by
  unfold schmidtNumber coherenceNumber
  congr 1
  ext k
  constructor
  · rintro ⟨m, w, hrank, hsum⟩
    have hoff : ∀ a i j, i ≠ j → w a (i, j) = 0 := by
      intro a i j hij
      have hdiag : (∑ b, proj (w b)) (i, j) (i, j) = 0 := by
        rw [← hsum]; simp [mcLift, hij]
      have hre : ∑ b : Fin m, Complex.normSq (w b (i, j)) = 0 := by
        have h0 := congrArg Complex.re hdiag
        simp only [Matrix.sum_apply, proj, Matrix.of_apply, Complex.re_sum,
          Complex.zero_re] at h0
        convert h0 using 1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
        Complex.normSq_nonneg (w b (i, j)))).mp hre a (Finset.mem_univ a)
      exact Complex.normSq_eq_zero.mp hzero
    refine ⟨m, fun a i => w a (i, i), ?_, ?_⟩
    · intro a
      have hmat : Matrix.of (fun i j => w a (i, j)) = Matrix.diagonal (fun i => w a (i, i)) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.diagonal, hij, hoff a i j hij]
      have hr : schmidtRank (w a) = coherenceRankVec (fun i => w a (i, i)) := by
        rw [schmidtRank, hmat, rank_diagonal_eq_coherenceRankVec]
      linarith [hrank a]
    · ext i j
      have h := congrFun (congrFun hsum (i, i)) (j, j)
      simpa [mcLift, proj, Matrix.sum_apply] using h
  · rintro ⟨m, v, hrank, hsum⟩
    refine ⟨m, fun a => mcVec (v a), ?_, ?_⟩
    · intro a
      rw [schmidtRank_mcVec]
      exact hrank a
    · ext ⟨i, j⟩ ⟨i', j'⟩
      by_cases h : i = j ∧ i' = j'
      · obtain ⟨rfl, rfl⟩ := h
        have h' := congrFun (congrFun hsum i) i'
        simpa [mcLift, mcVec, proj, Matrix.sum_apply] using h'
      · have hzero : ∀ a : Fin m, mcVec (v a) (i, j) * star (mcVec (v a) (i', j')) = 0 := by
          intro a
          by_cases h1 : i = j
          · have h2 : i' ≠ j' := fun h2 => h ⟨h1, h2⟩
            simp [mcVec, h2]
          · simp [mcVec, h1]
        simp only [mcLift, h, ite_false, proj, Matrix.of_apply, Matrix.sum_apply]
        symm
        exact Finset.sum_eq_zero fun a _ => hzero a

/-! ### Part (i): Schmidt rank does not increase under MCDC pure-state maps -/

private lemma mul_proj_mul_conjTranspose {ι κ : Type*} [Fintype ι]
    (A : Matrix κ ι ℂ) (v : ι → ℂ) :
    A * proj v * Aᴴ = proj (A.mulVec v) := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, proj, Matrix.of_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

private lemma rank_smul_eq {A B : Type*} [Fintype B] (c : ℂ) (hc : c ≠ 0)
    (M : Matrix A B ℂ) :
    (c • M).rank = M.rank := by
  have hrange : LinearMap.range (c • M).mulVecLin = LinearMap.range M.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨c • x, by rw [Matrix.mulVec_smul]⟩
    · rintro ⟨x, rfl⟩
      refine ⟨c⁻¹ • x, ?_⟩
      rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [Matrix.rank, Matrix.rank, hrange]

private lemma schmidtRank_eq_of_proj_eq {A B : Type*} [Fintype B]
    {u w : A × B → ℂ} (h : proj u = proj w) :
    schmidtRank u = schmidtRank w := by
  by_cases hw : ∀ p, w p = 0
  · have hu : ∀ p, u p = 0 := by
      intro p
      have hp := congrFun (congrFun h p) p
      simp only [proj, Matrix.of_apply, hw p, zero_mul, mul_eq_zero, star_eq_zero] at hp
      exact hp.elim id id
    have huw : u = w := funext fun p => by rw [hu p, hw p]
    rw [huw]
  · push Not at hw
    obtain ⟨p₀, hp₀⟩ := hw
    have hu₀ : u p₀ ≠ 0 := by
      intro h0
      have hp := congrFun (congrFun h p₀) p₀
      simp only [proj, Matrix.of_apply, h0, zero_mul] at hp
      have hne : w p₀ * star (w p₀) ≠ 0 := mul_ne_zero hp₀ (star_ne_zero.mpr hp₀)
      exact hne hp.symm
    let c : ℂ := star (w p₀) / star (u p₀)
    have hc : c ≠ 0 := div_ne_zero (star_ne_zero.mpr hp₀) (star_ne_zero.mpr hu₀)
    have hsmul : Matrix.of (fun a b => u (a, b)) = c • Matrix.of (fun a b => w (a, b)) := by
      ext a b
      have hp := congrFun (congrFun h (a, b)) p₀
      simp only [proj, Matrix.of_apply] at hp
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, c]
      have hstar : star (u p₀) ≠ 0 := star_ne_zero.mpr hu₀
      rw [div_mul_eq_mul_div, mul_comm (star (w p₀)), ← hp, mul_div_cancel_right₀ _ hstar]
    rw [schmidtRank, schmidtRank, hsmul, rank_smul_eq c hc]

private lemma rank_mul_unitary_left {D : ℕ} (U : Matrix (Fin D) (Fin D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (M : Matrix (Fin D) (Fin D) ℂ) :
    (U * M).rank = M.rank := by
  have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  apply le_antisymm
  · exact Matrix.rank_mul_le_right U M
  · calc M.rank = (Uᴴ * (U * M)).rank := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      _ ≤ (U * M).rank := Matrix.rank_mul_le_right Uᴴ (U * M)

private lemma rank_mul_unitary_transpose_right {D : ℕ} (V : Matrix (Fin D) (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) (M : Matrix (Fin D) (Fin D) ℂ) :
    (M * Vᵀ).rank = M.rank := by
  have h1 : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have h2 : Vᵀ * (Vᴴ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  apply le_antisymm
  · exact Matrix.rank_mul_le_left M Vᵀ
  · calc M.rank = (M * Vᵀ * (Vᴴ)ᵀ).rank := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
      _ ≤ (M * Vᵀ).rank := Matrix.rank_mul_le_left (M * Vᵀ) (Vᴴ)ᵀ

private lemma schmidtRank_localUnitary {D : ℕ}
    (U V : Matrix (Fin D) (Fin D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (ψ : Fin D × Fin D → ℂ) :
    schmidtRank ((U ⊗ₖ V).mulVec ψ) = schmidtRank ψ := by
  have hmat : Matrix.of (fun a b => ((U ⊗ₖ V).mulVec ψ) (a, b)) =
      U * Matrix.of (fun a b => ψ (a, b)) * Vᵀ := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => ?_
    ring
  rw [schmidtRank, hmat, rank_mul_unitary_transpose_right V hV,
    rank_mul_unitary_left U hU, ← schmidtRank]

private lemma one_le_schmidtRank_of_isUnitVec {D : ℕ} (ψ : Fin D × Fin D → ℂ)
    (hψ : IsUnitVec ψ) : 1 ≤ schmidtRank ψ := by
  have hne : ∃ p, ψ p ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ p : Fin D × Fin D, ‖ψ p‖ ^ 2 = 0 := by
      simp [hall]
    rw [IsUnitVec, h0] at hψ
    norm_num at hψ
  obtain ⟨⟨a, b⟩, hab⟩ := hne
  have hrange_ne : LinearMap.range (Matrix.of fun i j => ψ (i, j)).mulVecLin ≠ ⊥ := by
    intro hbot
    have hmem : (Matrix.of fun i j => ψ (i, j)).mulVec (Pi.single b 1) ∈
        LinearMap.range (Matrix.of fun i j => ψ (i, j)).mulVecLin :=
      ⟨Pi.single b 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have ha := congrFun hmem a
    simp [Matrix.mulVec, dotProduct, Pi.single_apply] at ha
    exact hab ha
  have hne0 : Module.finrank ℂ (LinearMap.range (Matrix.of fun i j => ψ (i, j)).mulVecLin) ≠ 0 := by
    intro h0
    exact hrange_ne (Submodule.finrank_eq_zero.mp h0)
  exact Nat.pos_of_ne_zero hne0

private lemma schmidtRank_le_one_of_single_support {D : ℕ} (φ : Fin D × Fin D → ℂ)
    (a b : Fin D) (hsupp : ∀ c d, (c, d) ≠ (a, b) → φ (c, d) = 0) :
    schmidtRank φ ≤ 1 := by
  let v : Fin D → ℂ := Pi.single a 1
  have hv_ne : v ≠ 0 := by
    intro h0
    have ha := congrFun h0 a
    simp [v] at ha
  have hle : LinearMap.range (Matrix.of fun i j => φ (i, j)).mulVecLin ≤
      Submodule.span ℂ ({v} : Set (Fin D → ℂ)) := by
    rintro y ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨φ (a, b) * x b, ?_⟩
    funext c
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, v, Pi.single_apply]
    by_cases hca : c = a
    · subst hca
      rw [if_pos rfl, mul_one, Finset.sum_eq_single b]
      · intro d _ hdb
        have hne : (c, d) ≠ (c, b) := fun heq => hdb (Prod.mk.inj heq).2
        simp [hsupp c d hne]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · rw [if_neg hca, mul_zero]
      symm
      refine Finset.sum_eq_zero fun d _ => ?_
      have hne : (c, d) ≠ (a, b) := fun heq => hca (Prod.mk.inj heq).1
      simp [hsupp c d hne]
  calc schmidtRank φ
      = Module.finrank ℂ (LinearMap.range (Matrix.of fun i j => φ (i, j)).mulVecLin) := rfl
    _ ≤ Module.finrank ℂ (Submodule.span ℂ ({v} : Set (Fin D → ℂ))) := Submodule.finrank_mono hle
    _ = 1 := finrank_span_singleton hv_ne

private lemma twirl_idem {D : ℕ} (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    twirl (twirl X) = twirl X := by
  ext p q
  by_cases h : (p.1 = p.2 ∧ q.1 = q.2) ∨ (p.1 = q.1 ∧ p.2 = q.2) <;> simp [twirl, h]

private lemma twirl_proj_decomp {D : ℕ} (ψ : Fin D × Fin D → ℂ) :
    twirl (proj ψ) = mcLift (proj fun i => ψ (i, i)) +
      ∑ p ∈ Finset.univ.filter (fun p : Fin D × Fin D => p.1 ≠ p.2),
        (ψ p * star (ψ p)) • Matrix.single p p 1 := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [twirl, mcLift, proj, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.single_apply, smul_eq_mul]
  by_cases hmc : p1 = p2 ∧ q1 = q2
  · obtain ⟨rfl, rfl⟩ := hmc
    rw [if_pos (Or.inl ⟨rfl, rfl⟩), if_pos ⟨rfl, rfl⟩]
    have hsum0 : ∑ r ∈ Finset.univ.filter (fun r : Fin D × Fin D => r.1 ≠ r.2),
        ψ r * star (ψ r) * (if r = (p1, p1) ∧ r = (q1, q1) then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hne : ¬ (r = (p1, p1) ∧ r = (q1, q1)) := fun h => hr (by rw [h.1])
      rw [if_neg hne, mul_zero]
    rw [hsum0, add_zero]
  · by_cases heq : (p1, p2) = (q1, q2)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hne : p1 ≠ p2 := fun h => hmc ⟨h, h⟩
      rw [if_pos (Or.inr ⟨rfl, rfl⟩), if_neg hmc, zero_add]
      rw [Finset.sum_eq_single (p1, p2)]
      · simp
      · intro r _ hrp
        have hnot : ¬ (r = (p1, p2) ∧ r = (p1, p2)) := fun h => hrp h.1
        rw [if_neg hnot, mul_zero]
      · intro hp
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (p1, p2), hne⟩) hp
    · have hcond : ¬ ((p1 = p2 ∧ q1 = q2) ∨ (p1 = q1 ∧ p2 = q2)) := by
        rintro (h | ⟨h1, h2⟩)
        · exact hmc h
        · exact heq (Prod.ext h1 h2)
      rw [if_neg hcond, if_neg hmc, zero_add]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      have hnot : ¬ (r = (p1, p2) ∧ r = (q1, q2)) := fun ⟨h1, h2⟩ => heq (h1.symm.trans h2)
      rw [if_neg hnot, mul_zero]

private lemma krausApply_add {K ι κ : Type*} [Fintype K] [Fintype ι]
    (E : K → Matrix κ ι ℂ) (X Y : Matrix ι ι ℂ) :
    QAlgorithms.krausApply E (X + Y) =
      QAlgorithms.krausApply E X + QAlgorithms.krausApply E Y := by
  simp [QAlgorithms.krausApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

private lemma krausApply_smul {K ι κ : Type*} [Fintype K] [Fintype ι]
    (E : K → Matrix κ ι ℂ) (c : ℂ) (X : Matrix ι ι ℂ) :
    QAlgorithms.krausApply E (c • X) = c • QAlgorithms.krausApply E X := by
  simp [QAlgorithms.krausApply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

private lemma krausApply_sum {K ι κ α : Type*} [Fintype K] [Fintype ι]
    (E : K → Matrix κ ι ℂ) (s : Finset α) (f : α → Matrix ι ι ℂ) :
    QAlgorithms.krausApply E (∑ a ∈ s, f a) = ∑ a ∈ s, QAlgorithms.krausApply E (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [QAlgorithms.krausApply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, krausApply_add, ih, Finset.sum_insert ha]

private lemma twirl_add {D : ℕ} (X Y : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    twirl (X + Y) = twirl X + twirl Y := by
  ext p q
  by_cases h : (p.1 = p.2 ∧ q.1 = q.2) ∨ (p.1 = q.1 ∧ p.2 = q.2) <;> simp [twirl, h]

private lemma twirl_smul {D : ℕ} (c : ℂ) (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    twirl (c • X) = c • twirl X := by
  ext p q
  by_cases h : (p.1 = p.2 ∧ q.1 = q.2) ∨ (p.1 = q.1 ∧ p.2 = q.2) <;> simp [twirl, h]

private lemma twirl_sum {D : ℕ} {α : Type*} (s : Finset α)
    (f : α → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    twirl (∑ a ∈ s, f a) = ∑ a ∈ s, twirl (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext p q; simp [twirl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, twirl_add, ih, Finset.sum_insert ha]

private lemma twirl_single_diag {D : ℕ} (p : Fin D × Fin D) :
    twirl (Matrix.single p p (1 : ℂ)) = Matrix.single p p 1 := by
  ext r s
  by_cases h : p = r ∧ p = s
  · obtain ⟨rfl, rfl⟩ := h
    simp [twirl]
  · simp [twirl, Matrix.single_apply, h]

private lemma corollary_2_part1 :
    ∀ (D : ℕ) (Λ : QAlgorithms.Superop (Fin D × Fin D) (Fin D × Fin D)), IsMCDC Λ →
      ∀ ψ φ : Fin D × Fin D → ℂ, IsUnitVec ψ → IsUnitVec φ → Λ (proj ψ) = proj φ →
        schmidtRank φ ≤ schmidtRank ψ := by
  intro D Λ hΛ ψ φ hψ hφ hmap
  rcases hΛ with ⟨U, hU, V, hV, hLU⟩ | ⟨E, ⟨hE_ch, hE_dep, hE_off⟩, hΛE⟩
  · -- Case 1: local unitary channel
    have hproj : proj φ = proj ((U ⊗ₖ V).mulVec ψ) := by
      rw [← hmap, hLU (proj ψ), mul_proj_mul_conjTranspose]
    rw [schmidtRank_eq_of_proj_eq hproj, schmidtRank_localUnitary U V hU hV ψ]
  · -- Case 2: twirl ∘ E ∘ twirl
    have hφ_twirl : twirl (proj φ) = proj φ := by
      rw [← hmap, hΛE (proj ψ), twirl_idem]
    by_cases hoff : ∃ a b : Fin D, a ≠ b ∧ φ (a, b) ≠ 0
    · obtain ⟨a, b, hab, hφab⟩ := hoff
      have hsupp : ∀ c d : Fin D, (c, d) ≠ (a, b) → φ (c, d) = 0 := by
        intro c d hcd
        have hEntry := congrFun (congrFun hφ_twirl (a, b)) (c, d)
        have hcond : ¬ ((a = b ∧ c = d) ∨ (a = c ∧ b = d)) := by
          rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
          · exact hab h1
          · exact hcd (Prod.ext h1.symm h2.symm)
        simp only [twirl, proj, Matrix.of_apply, hcond, ite_false] at hEntry
        have hstar : star (φ (c, d)) = 0 := (mul_eq_zero.mp hEntry.symm).resolve_left hφab
        exact star_eq_zero.mp hstar
      exact (schmidtRank_le_one_of_single_support φ a b hsupp).trans
        (one_le_schmidtRank_of_isUnitVec ψ hψ)
    · push Not at hoff
      let u : Fin D → ℂ := fun i => φ (i, i)
      let v : Fin D → ℂ := fun i => ψ (i, i)
      have hφ_mc : φ = mcVec u := by
        funext ⟨a, b⟩
        by_cases h : a = b
        · subst h; simp [mcVec, u]
        · simp [mcVec, h, hoff a b h]
      obtain ⟨m, K, hK_norm, hK_eq⟩ := hE_ch
      have hΛ_expand :
          proj φ = twirl (E (proj (mcVec v))) +
            ∑ p ∈ Finset.univ.filter (fun p : Fin D × Fin D => p.1 ≠ p.2),
              (ψ p * star (ψ p)) • Matrix.single p p 1 := by
        rw [← hmap, hΛE (proj ψ), twirl_proj_decomp ψ, ← proj_mcVec, hK_eq,
          krausApply_add, krausApply_sum, twirl_add, twirl_sum, ← hK_eq]
        congr 1
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [krausApply_smul, ← hK_eq, hE_off p.1 p.2 hp, twirl_smul, twirl_single_diag]
      have hψ_off : ∀ a b : Fin D, a ≠ b → ψ (a, b) = 0 := by
        intro a b hab
        have hdiag := congrArg Complex.re (congrFun (congrFun hΛ_expand (a, b)) (a, b))
        have hlhs : (proj φ (a, b) (a, b)).re = 0 := by
          simp [proj, hoff a b hab]
        have hpos1 : 0 ≤ (twirl (E (proj (mcVec v))) (a, b) (a, b)).re := by
          have htw : twirl (E (proj (mcVec v))) (a, b) (a, b) =
              E (proj (mcVec v)) (a, b) (a, b) := by simp [twirl]
          rw [htw, hK_eq]
          simp only [QAlgorithms.krausApply, Matrix.sum_apply, Complex.re_sum]
          refine Finset.sum_nonneg fun r _ => ?_
          rw [mul_proj_mul_conjTranspose]
          simp only [proj, Matrix.of_apply]
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
          exact Complex.normSq_nonneg _
        have hsum_val : (∑ p ∈ Finset.univ.filter (fun p : Fin D × Fin D => p.1 ≠ p.2),
            ((ψ p * star (ψ p)) • Matrix.single p p (1 : ℂ))) (a, b) (a, b) =
            ψ (a, b) * star (ψ (a, b)) := by
          simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          rw [Finset.sum_eq_single (a, b)]
          · simp
          · intro p _ hp
            have hne : ¬ (p = (a, b) ∧ p = (a, b)) := fun h => hp h.1
            rw [if_neg hne, mul_zero]
          · intro hmem
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩) hmem
        simp only [Matrix.add_apply, Complex.add_re, hlhs, hsum_val] at hdiag
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at hdiag
        have hns : Complex.normSq (ψ (a, b)) = 0 := by
          linarith [Complex.normSq_nonneg (ψ (a, b))]
        exact Complex.normSq_eq_zero.mp hns
      have hψ_mc : ψ = mcVec v := by
        funext ⟨a, b⟩
        by_cases h : a = b
        · subst h; simp [mcVec, v]
        · simp [mcVec, h, hψ_off a b h]
      have hu_unit : IsUnitVec u := by
        rw [IsUnitVec]
        have hsum : ∑ p : Fin D × Fin D, ‖φ p‖ ^ 2 = ∑ i : Fin D, ‖u i‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · intro j _ hji; simp [hoff i j hji.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [← hsum]; exact hφ
      have hv_unit : IsUnitVec v := by
        rw [IsUnitVec]
        have hsum : ∑ p : Fin D × Fin D, ‖ψ p‖ ^ 2 = ∑ i : Fin D, ‖v i‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · intro j _ hji; simp [hψ_off i j hji.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [← hsum]; exact hψ
      have hK_mc : ∀ (r : Fin m) (i j k : Fin D), i ≠ j → K r (i, j) (k, k) = 0 := by
        intro r i j k hij
        let X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := Matrix.single (k, k) (k, k) 1
        have hX_dep : mcDephase X = X := by
          ext p q
          by_cases h : (k, k) = p ∧ (k, k) = q
          · obtain ⟨rfl, rfl⟩ := h; simp [mcDephase, X]
          · simp [mcDephase, X, Matrix.single_apply, h]
        have hEX_zero : E X (i, j) (i, j) = 0 := by
          have h1 := congrFun (congrFun (hE_dep X) (i, j)) (i, j)
          rw [hX_dep] at h1
          simpa [mcDephase, hij] using h1
        have hEX_sum : E X (i, j) (i, j) = ∑ r' : Fin m, K r' (i, j) (k, k) * star (K r' (i, j) (k, k)) := by
          rw [hK_eq]
          simp only [QAlgorithms.krausApply, Matrix.sum_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply, X, Matrix.single_apply]
          refine Finset.sum_congr rfl fun r' _ => ?_
          rw [Finset.sum_eq_single (k, k)]
          · rw [Finset.sum_eq_single (k, k)]
            · simp
            · intro q _ hqk; simp [hqk.symm]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro p _ hpk
            have h0 : ∑ x : Fin D × Fin D,
                K r' (i, j) x * (if (k, k) = x ∧ (k, k) = p then (1 : ℂ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              simp [hpk.symm]
            rw [h0, zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hre : ∑ r' : Fin m, Complex.normSq (K r' (i, j) (k, k)) = 0 := by
          have h0 := congrArg Complex.re (hEX_sum.symm.trans hEX_zero)
          simp only [Complex.re_sum, Complex.zero_re] at h0
          convert h0 using 1
          refine Finset.sum_congr rfl fun r' _ => ?_
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ =>
          Complex.normSq_nonneg _)).mp hre r (Finset.mem_univ r)
        exact Complex.normSq_eq_zero.mp hzero
      let A : Fin m → Matrix (Fin D) (Fin D) ℂ :=
        fun r => Matrix.of fun i k => K r (i, i) (k, k)
      have hA_norm : QAlgorithms.IsKrausFamily A := by
        ext k k'
        have hnorm := congrFun (congrFun hK_norm (k, k)) (k', k')
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.one_apply, Prod.mk.injEq, and_self] at hnorm
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.one_apply, A, Matrix.of_apply]
        rw [← hnorm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · intro j _ hji
          rw [hK_mc r i j k hji.symm, star_zero, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      let Φ : QAlgorithms.Superop (Fin D) (Fin D) := QAlgorithms.krausApply A
      have hE_mcLift : ∀ Y : Matrix (Fin D) (Fin D) ℂ, E (mcLift Y) = mcLift (Φ Y) := by
        intro Y
        ext ⟨i, j⟩ ⟨i', j'⟩
        rw [hK_eq]
        simp only [QAlgorithms.krausApply, Φ, mcLift, A, Matrix.sum_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.of_apply]
        by_cases h : i = j ∧ i' = j'
        · obtain ⟨rfl, rfl⟩ := h
          rw [if_pos ⟨rfl, rfl⟩]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.sum_eq_single b']
          · congr 1
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single b]
            · simp
            · intro c _ hcb; simp [hcb.symm]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          · intro c' _ hcb'
            have h0 : ∑ x : Fin D × Fin D,
                K r (i, i) x * (if x.1 = x.2 ∧ b' = c' then Y x.1 b' else 0) = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              simp [hcb'.symm]
            rw [h0, zero_mul]
          · intro hb'; exact absurd (Finset.mem_univ b') hb'
        · rw [if_neg h]
          refine Finset.sum_eq_zero fun r _ => ?_
          refine Finset.sum_eq_zero fun q _ => ?_
          by_cases hq : q.1 = q.2
          · by_cases h1 : i = j
            · have h2 : i' ≠ j' := fun h2 => h ⟨h1, h2⟩
              have hkq : K r (i', j') q = 0 := by
                rcases q with ⟨q1, q2⟩; dsimp at hq; subst hq; exact hK_mc r i' j' q1 h2
              rw [hkq, star_zero, mul_zero]
            · have h0 : ∑ p : Fin D × Fin D,
                  K r (i, j) p * (if p.1 = p.2 ∧ q.1 = q.2 then Y p.1 q.1 else 0) = 0 := by
                refine Finset.sum_eq_zero fun p _ => ?_
                by_cases hp : p.1 = p.2
                · rcases p with ⟨p1, p2⟩; dsimp at hp; subst hp
                  rw [hK_mc r i j p1 h1, zero_mul]
                · simp [hp]
              rw [h0, zero_mul]
          · have h0 : ∑ p : Fin D × Fin D,
                K r (i, j) p * (if p.1 = p.2 ∧ q.1 = q.2 then Y p.1 q.1 else 0) = 0 := by
              refine Finset.sum_eq_zero fun p _ => ?_
              simp [hq]
            rw [h0, zero_mul]
      have hΦ_DIO : IsDIO Φ := by
        refine ⟨⟨m, A, hA_norm, fun _ => rfl⟩, fun Y => ?_⟩
        have h1 : mcLift (Φ (dephase Y)) = mcLift (dephase (Φ Y)) := by
          rw [← hE_mcLift, ← mcDephase_mcLift, hE_dep, hE_mcLift, mcDephase_mcLift]
        have h2 := congrArg mcDiag h1
        simpa [mcDiag_mcLift] using h2
      have hΦ_map : Φ (proj v) = proj u := by
        have h1 : mcLift (Φ (proj v)) = mcLift (proj u) := by
          calc mcLift (Φ (proj v))
              = twirl (mcLift (Φ (proj v))) := (twirl_mcLift _).symm
            _ = twirl (E (mcLift (proj v))) := by rw [hE_mcLift]
            _ = twirl (E (twirl (mcLift (proj v)))) := by rw [twirl_mcLift]
            _ = Λ (proj ψ) := by rw [hΛE, hψ_mc, proj_mcVec]
            _ = proj φ := hmap
            _ = mcLift (proj u) := by rw [hφ_mc, proj_mcVec]
        have h2 := congrArg mcDiag h1
        simpa [mcDiag_mcLift] using h2
      rw [hφ_mc, hψ_mc, schmidtRank_mcVec, schmidtRank_mcVec]
      exact SchmidtNonAdd.corollary_1 D D Φ hΦ_DIO v u hv_unit hu_unit hΦ_map

/-! ### Part (ii): Arbitrarily large Schmidt number increase under MCDC -/

private lemma coherenceRankVec_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (v : α → ℂ) :
    coherenceRankVec (v ∘ e.symm) = coherenceRankVec v := by
  classical
  have hsupp : Function.support (v ∘ e.symm) = e '' Function.support v := by
    ext b
    simp only [Function.mem_support, Function.comp_apply, Set.mem_image]
    constructor
    · intro h
      exact ⟨e.symm b, h, e.apply_symm_apply b⟩
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
  rw [coherenceRankVec, coherenceRankVec, hsupp, Set.ncard_image_of_injective _ e.injective]

private lemma coherenceNumber_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (ρ : Matrix α α ℂ) :
    coherenceNumber (ρ.submatrix e.symm e.symm) = coherenceNumber ρ := by
  unfold coherenceNumber
  congr 1
  ext k
  constructor
  · rintro ⟨m, w, hrank, hsum⟩
    refine ⟨m, fun a => w a ∘ e, ?_, ?_⟩
    · intro a
      have hEq : w a = (w a ∘ e) ∘ e.symm := by funext b; simp
      have hr : coherenceRankVec (w a ∘ e) = coherenceRankVec (w a) := by
        conv_rhs => rw [hEq]
        exact (coherenceRankVec_comp_equiv e (w a ∘ e)).symm
      rw [hr]; exact hrank a
    · ext i j
      have h := congrFun (congrFun hsum (e i)) (e j)
      simpa [proj, Matrix.submatrix_apply, Matrix.sum_apply] using h
  · rintro ⟨m, v, hrank, hsum⟩
    refine ⟨m, fun a => v a ∘ e.symm, ?_, ?_⟩
    · intro a
      rw [coherenceRankVec_comp_equiv]
      exact hrank a
    · ext i j
      have h := congrFun (congrFun hsum (e.symm i)) (e.symm j)
      simpa [proj, Matrix.submatrix_apply, Matrix.sum_apply] using h

private lemma isDensityMatrix_proj_of_isUnitVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℂ) (hw : IsUnitVec w) :
    QAlgorithms.IsDensityMatrix (proj w) := by
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp [proj, Matrix.conjTranspose_apply, mul_comm]
    · intro x
      have hval : star x ⬝ᵥ (proj w).mulVec x =
          (∑ i : ι, star (x i) * w i) * star (∑ j : ι, star (x j) * w j) := by
        simp only [dotProduct, Matrix.mulVec, proj, Matrix.of_apply, Pi.star_apply,
          star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hval, Complex.star_def, Complex.mul_conj]
      exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)
  · simp only [Matrix.trace, Matrix.diag, proj, Matrix.of_apply]
    have hsum : ∑ i : ι, w i * star (w i) = ((∑ i : ι, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hsum, hw, Complex.ofReal_one]

private lemma lift_dio_to_mcdc_core {D : ℕ} (Φ : QAlgorithms.Superop (Fin D) (Fin D))
    (hΦ : IsDIO Φ) :
    ∃ E : QAlgorithms.Superop (Fin D × Fin D) (Fin D × Fin D),
      IsMCDCCore E ∧ ∀ Y : Matrix (Fin D) (Fin D) ℂ, E (mcLift Y) = mcLift (Φ Y) := by
  obtain ⟨⟨m, M, hM_norm, hM_eq⟩, hΦ_dep⟩ := hΦ
  let idxEquiv : Fin m ⊕ (Fin D × Fin D) ≃ Fin (Fintype.card (Fin m ⊕ (Fin D × Fin D))) :=
    Fintype.equivFin _
  let Kraw : Fin m ⊕ (Fin D × Fin D) → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ
    | Sum.inl r => Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then M r p.1 q.1 else 0
    | Sum.inr p₀ => if p₀.1 = p₀.2 then 0 else Matrix.single p₀ p₀ 1
  let K : Fin (Fintype.card (Fin m ⊕ (Fin D × Fin D))) →
      Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
    fun t => Kraw (idxEquiv.symm t)
  have hK_sum_eq : ∀ f : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ →
      Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ,
      (∑ t, f (K t)) = (∑ r : Fin m, f (Kraw (Sum.inl r))) +
        (∑ p₀ : Fin D × Fin D, f (Kraw (Sum.inr p₀))) := by
    intro f
    rw [Fintype.sum_equiv idxEquiv.symm _ (fun s => f (Kraw s)) (fun _ => rfl),
      Fintype.sum_sum_type]
  have hK_norm : QAlgorithms.IsKrausFamily K := by
    rw [QAlgorithms.IsKrausFamily]
    change ∑ t, (K t)ᴴ * K t = 1
    rw [hK_sum_eq (fun A => Aᴴ * A)]
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : i = j ∧ i' = j'
    · obtain ⟨rfl, rfl⟩ := h1
      have hpart2 : ∑ p₀ : Fin D × Fin D, ∑ x : Fin D × Fin D,
          star (Kraw (Sum.inr p₀) x (i, i)) * Kraw (Sum.inr p₀) x (i', i') = 0 := by
        refine Finset.sum_eq_zero fun p₀ _ => Finset.sum_eq_zero fun x _ => ?_
        by_cases hp : p₀.1 = p₀.2
        · simp [Kraw, hp]
        · have hne : p₀ ≠ (i, i) := fun h => hp (by rw [h])
          simp [Kraw, hp, hne]
      rw [hpart2, add_zero]
      simp only [and_self]
      have hM := congrFun (congrFun hM_norm i) i'
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply] at hM
      rw [← hM]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp [Kraw]
      · intro b _ hba; simp [Kraw, hba.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · have hpart1 : ∑ r : Fin m, ∑ x : Fin D × Fin D,
          star (Kraw (Sum.inl r) x (i, j)) * Kraw (Sum.inl r) x (i', j') = 0 := by
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun x _ => ?_
        by_cases hij : i = j
        · have hij' : i' ≠ j' := fun h => h1 ⟨hij, h⟩
          simp [Kraw, hij']
        · simp [Kraw, hij]
      rw [hpart1, zero_add]
      by_cases heq : i = i' ∧ j = j'
      · obtain ⟨rfl, rfl⟩ := heq
        have hij : i ≠ j := fun h => h1 ⟨h, h⟩
        rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single (i, j)]
        · rw [Finset.sum_eq_single (i, j)]
          · simp [Kraw, hij]
          · intro x _ hx; simp [Kraw, hij, hx.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro p₀ _ hp₀
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hdiag : p₀.1 = p₀.2
          · simp [Kraw, hdiag]
          · simp [Kraw, hdiag, hp₀]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [if_neg heq]
        refine Finset.sum_eq_zero fun p₀ _ => Finset.sum_eq_zero fun x _ => ?_
        by_cases hdiag : p₀.1 = p₀.2
        · simp [Kraw, hdiag]
        · by_cases hpi : p₀ = (i, j)
          · have hpi' : p₀ ≠ (i', j') := fun h => heq (Prod.mk.inj (hpi.symm.trans h))
            simp [Kraw, hdiag, hpi']
          · simp [Kraw, hdiag, hpi]
  let E : QAlgorithms.Superop (Fin D × Fin D) (Fin D × Fin D) := QAlgorithms.krausApply K
  have hE_formula : ∀ X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ,
      E X = mcLift (Φ (mcDiag X)) +
        Matrix.diagonal (fun p : Fin D × Fin D => if p.1 = p.2 then 0 else X p p) := by
    intro X
    change ∑ t, K t * X * (K t)ᴴ = _
    rw [hK_sum_eq (fun A => A * X * Aᴴ)]
    congr 1
    · ext ⟨i, j⟩ ⟨i', j'⟩
      rw [hM_eq]
      simp only [QAlgorithms.krausApply, mcLift, mcDiag, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases h : i = j ∧ i' = j'
      · obtain ⟨rfl, rfl⟩ := h
        rw [if_pos ⟨rfl, rfl⟩]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single b']
        · congr 1
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single b]
            · simp [Kraw]
            · intro c _ hcb; simp [Kraw, hcb.symm]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          · simp [Kraw]
        · intro c' _ hcb'; simp [Kraw, hcb'.symm]
        · intro hb'; exact absurd (Finset.mem_univ b') hb'
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun q _ => ?_
        by_cases h1 : i = j
        · have h2 : i' ≠ j' := fun h2 => h ⟨h1, h2⟩
          simp [Kraw, h2]
        · have h0 : ∑ x : Fin D × Fin D, Kraw (Sum.inl r) (i, j) x * X x q = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            simp [Kraw, h1]
          rw [h0, zero_mul]
    · ext p q
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply]
      by_cases hpq : p = q
      · subst hpq
        rw [if_pos rfl]
        by_cases hdiag : p.1 = p.2
        · rw [if_pos hdiag]
          refine Finset.sum_eq_zero fun p₀ _ => Finset.sum_eq_zero fun x _ => ?_
          by_cases hp₀ : p₀.1 = p₀.2
          · simp [Kraw, hp₀]
          · have hne : p₀ ≠ p := fun h => hp₀ (by rw [h]; exact hdiag)
            simp [Kraw, hp₀, hne]
        · rw [if_neg hdiag, Finset.sum_eq_single p]
          · rw [Finset.sum_eq_single p]
            · rw [Finset.sum_eq_single p]
              · simp [Kraw, hdiag]
              · intro x _ hx; simp [Kraw, hdiag, hx.symm]
              · intro hm; exact absurd (Finset.mem_univ p) hm
            · intro y _ hy; simp [Kraw, hdiag, hy.symm]
            · intro hm; exact absurd (Finset.mem_univ p) hm
          · intro p₀ _ hp₀
            refine Finset.sum_eq_zero fun y _ => ?_
            by_cases hd : p₀.1 = p₀.2
            · simp [Kraw, hd]
            · simp [Kraw, hd, hp₀]
          · intro hm; exact absurd (Finset.mem_univ p) hm
      · rw [if_neg hpq]
        refine Finset.sum_eq_zero fun p₀ _ => Finset.sum_eq_zero fun y _ => ?_
        by_cases hd : p₀.1 = p₀.2
        · simp [Kraw, hd]
        · by_cases hq : p₀ = q
          · have hp : p₀ ≠ p := fun h => hpq (h.symm.trans hq)
            have h0 : ∑ x : Fin D × Fin D, Kraw (Sum.inr p₀) p x * X x y = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              simp [Kraw, hd, hp]
            rw [h0, zero_mul]
          · simp [Kraw, hd, hq]
  refine ⟨E, ⟨⟨_, K, hK_norm, fun _ => rfl⟩, ?_, ?_⟩, ?_⟩
  · -- E (mcDephase X) = mcDephase (E X)
    intro X
    rw [hE_formula, hE_formula]
    have h1 : mcDiag (mcDephase X) = dephase (mcDiag X) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [mcDiag, mcDephase, dephase]
      · simp [mcDiag, mcDephase, dephase, Matrix.diagonal, hij]
    have h2 : Matrix.diagonal (fun p : Fin D × Fin D =>
        if p.1 = p.2 then 0 else mcDephase X p p) = 0 := by
      ext p q
      by_cases hpq : p = q
      · subst hpq; by_cases h : p.1 = p.2 <;> simp [mcDephase, h]
      · simp [Matrix.diagonal, hpq]
    have h3 : mcDephase (mcLift (Φ (mcDiag X)) +
        Matrix.diagonal (fun p : Fin D × Fin D => if p.1 = p.2 then 0 else X p p)) =
        mcLift (dephase (Φ (mcDiag X))) := by
      ext ⟨p1, p2⟩ ⟨q1, q2⟩
      by_cases h2' : p1 = p2 ∧ q1 = q2
      · obtain ⟨rfl, rfl⟩ := h2'
        by_cases hpq : p1 = q1
        · subst hpq; simp [mcDephase, mcLift, dephase]
        · have hne : (p1, p1) ≠ (q1, q1) := fun h => hpq (Prod.mk.inj h).1
          simp [mcDephase, mcLift, dephase, Matrix.diagonal, hpq, hne]
      · have hnot : ¬ ((p1, p2) = (q1, q2) ∧ p1 = p2) := by
          rintro ⟨h1a, h1b⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1a
          exact h2' ⟨h1b, h1b⟩
        simp only [mcDephase, mcLift, Matrix.of_apply, if_neg hnot, if_neg h2']
    rw [h1, h2, add_zero, hΦ_dep, h3]
  · -- E (Matrix.single (i, j) (i, j) 1) = Matrix.single (i, j) (i, j) 1 for i ≠ j
    intro i j hij
    rw [hE_formula]
    have h1 : mcDiag (Matrix.single (i, j) (i, j) (1 : ℂ)) = 0 := by
      ext a b
      simp only [mcDiag, Matrix.of_apply, Matrix.single_apply, Matrix.zero_apply]
      rw [if_neg (fun h => hij (by have := Prod.mk.inj h.1; exact this.1.trans this.2.symm))]
    have hΦ0 : Φ 0 = 0 := by
      rw [hM_eq]; simp [QAlgorithms.krausApply]
    have hmc0 : mcLift (0 : Matrix (Fin D) (Fin D) ℂ) = 0 := by
      ext p q; simp [mcLift]
    rw [h1, hΦ0, hmc0, zero_add]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      by_cases hp : (i, j) = p
      · subst hp; simp [Matrix.diagonal, hij]
      · by_cases hd : p.1 = p.2 <;> simp [Matrix.diagonal, Matrix.single_apply, hp, hd]
    · have hne : ¬ ((i, j) = p ∧ (i, j) = q) := fun ⟨h1, h2⟩ => hpq (h1.symm.trans h2)
      simp [Matrix.diagonal, Matrix.single_apply, hpq, hne]
  · -- E (mcLift Y) = mcLift (Φ Y)
    intro Y
    rw [hE_formula, mcDiag_mcLift]
    have h0 : Matrix.diagonal (fun p : Fin D × Fin D =>
        if p.1 = p.2 then 0 else mcLift Y p p) = 0 := by
      ext p q
      by_cases hpq : p = q
      · subst hpq; by_cases h : p.1 = p.2 <;> simp [mcLift, h]
      · simp [Matrix.diagonal, hpq]
    rw [h0, add_zero]

private lemma extend_dio_from_fin2 {D : ℕ} (hD : 2 ≤ D)
    (Λ₁ : QAlgorithms.Superop (Fin 2) (Fin D)) (hΛ₁ : IsDIO Λ₁) :
    ∃ Φ : QAlgorithms.Superop (Fin D) (Fin D),
      IsDIO Φ ∧
      ∀ X : Matrix (Fin D) (Fin D) ℂ,
        (∀ k : Fin D, ¬ k.val < 2 → X k k = 0) →
        Φ X = Λ₁ (Matrix.of fun a b : Fin 2 => X ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) := by
  obtain ⟨⟨m, K₁, hK₁_norm, hK₁_eq⟩, hΛ₁_dep⟩ := hΛ₁
  let idxEquiv : Fin m ⊕ Fin D ≃ Fin (m + D) := finSumFinEquiv
  let Kraw : Fin m ⊕ Fin D → Matrix (Fin D) (Fin D) ℂ
    | Sum.inl r => Matrix.of fun i j => if h : j.val < 2 then K₁ r i ⟨j.val, h⟩ else 0
    | Sum.inr k => if k.val < 2 then 0 else Matrix.single k k 1
  have hKinl_pos : ∀ (r : Fin m) (i j : Fin D) (hj : j.val < 2),
      Kraw (Sum.inl r) i j = K₁ r i ⟨j.val, hj⟩ := fun r i j hj => by
    simp only [Kraw, Matrix.of_apply, dif_pos hj]
  have hKinl_neg : ∀ (r : Fin m) (i j : Fin D), ¬ j.val < 2 →
      Kraw (Sum.inl r) i j = 0 := fun r i j hj => by
    simp only [Kraw, Matrix.of_apply, dif_neg hj]
  have hKinr_pos : ∀ (k : Fin D), k.val < 2 → Kraw (Sum.inr k) = 0 := fun k hk => by
    simp only [Kraw, if_pos hk]
  have hKinr_neg : ∀ (k : Fin D), ¬ k.val < 2 → Kraw (Sum.inr k) = Matrix.single k k 1 :=
    fun k hk => by simp only [Kraw, if_neg hk]
  let K : Fin (m + D) → Matrix (Fin D) (Fin D) ℂ := fun t => Kraw (idxEquiv.symm t)
  have hK_sum_eq : ∀ f : Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ,
      (∑ t, f (K t)) = (∑ r : Fin m, f (Kraw (Sum.inl r))) +
        (∑ k : Fin D, f (Kraw (Sum.inr k))) := by
    intro f
    rw [Fintype.sum_equiv idxEquiv.symm _ (fun s => f (Kraw s)) (fun _ => rfl),
      Fintype.sum_sum_type]
  have hK_norm : QAlgorithms.IsKrausFamily K := by
    rw [QAlgorithms.IsKrausFamily]
    change ∑ t, (K t)ᴴ * K t = 1
    rw [hK_sum_eq (fun A => Aᴴ * A)]
    ext j j'
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    by_cases hjj : j.val < 2 ∧ j'.val < 2
    · obtain ⟨hj, hj'⟩ := hjj
      have hpart2 : ∑ k : Fin D, ∑ i : Fin D,
          star (Kraw (Sum.inr k) i j) * Kraw (Sum.inr k) i j' = 0 := by
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
        by_cases hk : k.val < 2
        · rw [hKinr_pos k hk]; simp
        · have hne : k ≠ j := fun h => hk (by rw [h]; exact hj)
          rw [hKinr_neg k hk]; simp [Matrix.single_apply, hne]
      rw [hpart2, add_zero]
      have hM := congrFun (congrFun hK₁_norm ⟨j.val, hj⟩) ⟨j'.val, hj'⟩
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Fin.mk.injEq] at hM
      have hfin : (j = j') ↔ (j.val = j'.val) := Fin.ext_iff
      simp only [hfin, ← hM]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hKinl_pos r i j hj, hKinl_pos r i j' hj']
    · have hpart1 : ∑ r : Fin m, ∑ i : Fin D,
          star (Kraw (Sum.inl r) i j) * Kraw (Sum.inl r) i j' = 0 := by
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun i _ => ?_
        by_cases hj : j.val < 2
        · have hj' : ¬ j'.val < 2 := fun h => hjj ⟨hj, h⟩
          rw [hKinl_neg r i j' hj', mul_zero]
        · rw [hKinl_neg r i j hj, star_zero, zero_mul]
      rw [hpart1, zero_add]
      by_cases heq : j = j'
      · subst heq
        have hj : ¬ j.val < 2 := fun h => hjj ⟨h, h⟩
        rw [if_pos rfl, Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single j]
          · rw [hKinr_neg j hj]; simp
          · intro i _ hi; rw [hKinr_neg j hj]; simp [Matrix.single_apply, hi.symm]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        · intro k _ hk
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hk2 : k.val < 2
          · rw [hKinr_pos k hk2]; simp
          · rw [hKinr_neg k hk2]; simp [Matrix.single_apply, hk]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      · rw [if_neg heq]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
        by_cases hk2 : k.val < 2
        · rw [hKinr_pos k hk2]; simp
        · rw [hKinr_neg k hk2]
          by_cases hkj : k = j
          · have hkj' : k ≠ j' := fun h => heq (hkj.symm.trans h)
            simp [Matrix.single_apply, hkj']
          · simp [Matrix.single_apply, hkj]
  let Φ : QAlgorithms.Superop (Fin D) (Fin D) := QAlgorithms.krausApply K
  let restr2 : Matrix (Fin D) (Fin D) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun X => Matrix.of fun a b => X ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
  have hΦ_formula : ∀ X : Matrix (Fin D) (Fin D) ℂ,
      Φ X = Λ₁ (restr2 X) + Matrix.diagonal (fun k : Fin D => if k.val < 2 then 0 else X k k) := by
    intro X
    change ∑ t, K t * X * (K t)ᴴ = _
    rw [hK_sum_eq (fun A => A * X * Aᴴ)]
    congr 1
    · ext i i'
      rw [hK₁_eq]
      simp only [QAlgorithms.krausApply, restr2, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsum_cast : ∀ (f : Fin D → ℂ), (∀ k : Fin D, ¬ k.val < 2 → f k = 0) →
          ∑ k : Fin D, f k = ∑ b : Fin 2, f ⟨b.val, by omega⟩ := by
        intro f hf
        rw [Fin.sum_univ_two]
        have hsub : ∑ k : Fin D, f k =
            ∑ k ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin D)), f k := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          apply hf k
          intro hlt
          apply hk
          have h01 : k.val = 0 ∨ k.val = 1 := by omega
          rcases h01 with h0 | h1
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h0))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h1)))
        rw [hsub, Finset.sum_pair (by intro h; have := congrArg Fin.val h; norm_num at this)]
        rfl
      rw [hsum_cast (fun k => (∑ x : Fin D, Kraw (Sum.inl r) i x * X x k) *
            star (Kraw (Sum.inl r) i' k)) (fun k hk => by rw [hKinl_neg r i' k hk, star_zero, mul_zero])]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb : (⟨b.val, by omega⟩ : Fin D).val < 2 := b.isLt
      rw [hKinl_pos r i' ⟨b.val, by omega⟩ hb]
      congr 1
      rw [hsum_cast (fun x => Kraw (Sum.inl r) i x * X x ⟨b.val, by omega⟩)
        (fun x hx => by rw [hKinl_neg r i x hx, zero_mul])]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha : (⟨a.val, by omega⟩ : Fin D).val < 2 := a.isLt
      rw [hKinl_pos r i ⟨a.val, by omega⟩ ha]
    · ext i i'
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply]
      by_cases hii : i = i'
      · subst hii
        rw [if_pos rfl]
        by_cases hi : i.val < 2
        · rw [if_pos hi]
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun y _ => ?_
          by_cases hk : k.val < 2
          · rw [hKinr_pos k hk]; simp
          · have hne : k ≠ i := fun h => hk (by rw [h]; exact hi)
            rw [hKinr_neg k hk]
            have h0 : ∑ x : Fin D, Matrix.single k k (1 : ℂ) i x * X x y = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              simp [Matrix.single_apply, hne]
            rw [h0, zero_mul]
        · rw [if_neg hi, Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single i]
              · rw [hKinr_neg i hi]; simp
              · intro x _ hx; rw [hKinr_neg i hi]; simp [Matrix.single_apply, hx.symm]
              · intro hm; exact absurd (Finset.mem_univ i) hm
            · intro y _ hy; rw [hKinr_neg i hi]; simp [Matrix.single_apply, hy.symm]
            · intro hm; exact absurd (Finset.mem_univ i) hm
          · intro k _ hk
            refine Finset.sum_eq_zero fun y _ => ?_
            by_cases hk2 : k.val < 2
            · rw [hKinr_pos k hk2]; simp
            · rw [hKinr_neg k hk2]
              have h0 : ∑ x : Fin D, Matrix.single k k (1 : ℂ) i x * X x y = 0 := by
                refine Finset.sum_eq_zero fun x _ => ?_
                simp [Matrix.single_apply, hk]
              rw [h0, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ i) hm
      · rw [if_neg hii]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun y _ => ?_
        by_cases hk2 : k.val < 2
        · rw [hKinr_pos k hk2]; simp
        · rw [hKinr_neg k hk2]
          by_cases hki' : k = i'
          · have hki : k ≠ i := fun h => hii (h.symm.trans hki')
            have h0 : ∑ x : Fin D, Matrix.single k k (1 : ℂ) i x * X x y = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              simp [Matrix.single_apply, hki]
            rw [h0, zero_mul]
          · simp [Matrix.single_apply, hki']
  refine ⟨Φ, ⟨⟨m + D, K, hK_norm, fun _ => rfl⟩, ?_⟩, ?_⟩
  · intro X
    rw [hΦ_formula, hΦ_formula]
    have hr : restr2 (dephase X) = dephase (restr2 X) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [restr2, dephase]
      · have hne : (⟨a.val, by omega⟩ : Fin D) ≠ ⟨b.val, by omega⟩ :=
          fun h => hab (Fin.ext (by simpa using congrArg Fin.val h))
        simp [restr2, dephase, Matrix.diagonal, hab, hne]
    rw [hr, hΛ₁_dep]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [dephase]
    · simp [dephase, Matrix.diagonal, hij]
  · intro X hX
    rw [hΦ_formula]
    have h0 : Matrix.diagonal (fun k : Fin D => if k.val < 2 then 0 else X k k) = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
        by_cases hi : i.val < 2
        · rw [if_pos hi]
        · rw [if_neg hi, hX i hi]
      · simp [Matrix.diagonal, hij]
    rw [h0, add_zero]

private lemma rhoD_inl_entry (d : ℕ) (hd : 1 ≤ d) (i j : Fin d) :
    rhoD d (Sum.inl i) (Sum.inl j) =
      if i = j then (((1 / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ)) : ℂ) else 0 := by
  simp only [rhoD, Matrix.smul_apply, Matrix.sum_apply, proj, Matrix.of_apply, phiK, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Finset.sum_eq_single i]
    · simp only [ite_true]
      have hd1 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
      have hsq : (((1 / Real.sqrt ((d : ℝ) + 1) : ℝ) : ℂ) *
          star ((1 / Real.sqrt ((d : ℝ) + 1) : ℝ) : ℂ)) =
          (((1 / ((d : ℝ) + 1) : ℝ)) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1
        rw [one_div_mul_one_div, Real.mul_self_sqrt hd1]
      rw [hsq, ← Complex.ofReal_mul]
      congr 1
      exact one_div_mul_one_div _ _
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  · rw [if_neg hij]
    have h0 : ∑ k : Fin d,
        (if i = k then ((1 / Real.sqrt ((d : ℝ) + 1) : ℝ) : ℂ) else 0) *
        star (if j = k then ((1 / Real.sqrt ((d : ℝ) + 1) : ℝ) : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i = k
      · subst hik; rw [if_neg (Ne.symm hij), star_zero, mul_zero]
      · rw [if_neg hik, zero_mul]
    rw [h0, mul_zero]

private lemma corollary_2_part2 :
    ∀ N : ℕ, ∃ (D : ℕ) (Λ : QAlgorithms.Superop (Fin D × Fin D) (Fin D × Fin D))
        (σ : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ),
      IsMCDC Λ ∧ QAlgorithms.IsDensityMatrix σ ∧ (¬ ∃ v, Λ σ = proj v) ∧
        schmidtNumber (Λ σ) ≥ schmidtNumber σ + N := by
  intro N
  obtain ⟨d, hd_ge, hd_prime⟩ := Nat.exists_infinite_primes (N + 2)
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  obtain ⟨⟨Λ₀, hΛ₀_DIO, hΛ₀_map⟩, hcoh_iff, _⟩ := SchmidtNonAdd.theorem_3 d hd1
  have hcoh_rho : coherenceNumber (rhoD d) = d + 1 := hcoh_iff.mpr (Or.inr hd_prime)
  let D : ℕ := d + d
  have hD2 : 2 ≤ D := by omega
  let e : Fin d ⊕ Fin d ≃ Fin D := finSumFinEquiv
  obtain ⟨⟨m₀, K₀, hK₀_norm, hK₀_eq⟩, hΛ₀_dep⟩ := hΛ₀_DIO
  let K₁ : Fin m₀ → Matrix (Fin D) (Fin 2) ℂ :=
    fun r => Matrix.of fun i j => K₀ r (e.symm i) j
  have hK₁_norm : QAlgorithms.IsKrausFamily K₁ := by
    ext a b
    have h0 := congrFun (congrFun hK₀_norm a) b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply] at h0 ⊢
    rw [← h0]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact Fintype.sum_equiv e.symm _ _ fun i => by simp [K₁]
  let Λ₁ : QAlgorithms.Superop (Fin 2) (Fin D) := QAlgorithms.krausApply K₁
  have hΛ₁_eq : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, Λ₁ X = (Λ₀ X).submatrix e.symm e.symm := by
    intro X
    ext i j
    rw [hK₀_eq]
    simp [Λ₁, K₁, QAlgorithms.krausApply, Matrix.submatrix_apply, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hΛ₁_DIO : IsDIO Λ₁ := by
    refine ⟨⟨m₀, K₁, hK₁_norm, fun _ => rfl⟩, fun X => ?_⟩
    rw [hΛ₁_eq, hΛ₁_eq, hΛ₀_dep]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [dephase, Matrix.submatrix_apply]
    · have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
      simp [dephase, Matrix.submatrix_apply, Matrix.diagonal, hij, hne]
  obtain ⟨Φ, hΦ_DIO, hΦ_agree⟩ := extend_dio_from_fin2 hD2 Λ₁ hΛ₁_DIO
  obtain ⟨E, hE_core, hE_mc⟩ := lift_dio_to_mcdc_core Φ hΦ_DIO
  let Λ : QAlgorithms.Superop (Fin D × Fin D) (Fin D × Fin D) := fun X => twirl (E (twirl X))
  let ψ₀ : Fin D → ℂ := fun i => if i.val < 2 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
  have hψ₀_pos : ∀ k : Fin D, k.val < 2 → ψ₀ k = ((1 / Real.sqrt 2 : ℝ) : ℂ) :=
    fun k hk => by simp only [ψ₀, if_pos hk]
  have hψ₀_neg : ∀ k : Fin D, ¬ k.val < 2 → ψ₀ k = 0 :=
    fun k hk => by simp only [ψ₀, if_neg hk]
  let σ : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := mcLift (proj ψ₀)
  have hψ₀_unit : IsUnitVec ψ₀ := by
    rw [IsUnitVec]
    have hsub : ∑ i : Fin D, ‖ψ₀ i‖ ^ 2 =
        ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin D)), ‖ψ₀ i‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      have hk2 : ¬ k.val < 2 := by
        intro hlt
        apply hk
        have h01 : k.val = 0 ∨ k.val = 1 := by omega
        rcases h01 with h0 | h1
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h0))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h1)))
      rw [hψ₀_neg k hk2]; simp
    rw [hsub, Finset.sum_pair (by intro h; have := congrArg Fin.val h; norm_num at this)]
    rw [hψ₀_pos ⟨0, by omega⟩ (by simp), hψ₀_pos ⟨1, by omega⟩ (by simp)]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hmc_unit : IsUnitVec (mcVec ψ₀) := by
    rw [IsUnitVec]
    have hsum : ∑ p : Fin D × Fin D, ‖mcVec ψ₀ p‖ ^ 2 = ∑ i : Fin D, ‖ψ₀ i‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [mcVec]
      · intro j _ hji; simp [mcVec, hji.symm]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hsum]; exact hψ₀_unit
  have hσ_dens : QAlgorithms.IsDensityMatrix σ := by
    rw [show σ = proj (mcVec ψ₀) by exact (proj_mcVec ψ₀).symm]
    exact isDensityMatrix_proj_of_isUnitVec (mcVec ψ₀) hmc_unit
  have hΛσ : Λ σ = mcLift ((rhoD d).submatrix e.symm e.symm) := by
    have hrestr : Matrix.of (fun a b : Fin 2 => (proj ψ₀) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
        maxCoh 2 := by
      ext a b
      simp only [proj, maxCoh, Matrix.of_apply]
      rw [hψ₀_pos ⟨a.val, by omega⟩ a.isLt, hψ₀_pos ⟨b.val, by omega⟩ b.isLt]
      norm_num
    have hΦσ : Φ (proj ψ₀) = (rhoD d).submatrix e.symm e.symm := by
      rw [hΦ_agree (proj ψ₀) (fun k hk => by simp only [proj, Matrix.of_apply]; rw [hψ₀_neg k hk, zero_mul]),
        hrestr, hΛ₁_eq, hΛ₀_map]
    simp only [Λ, σ, twirl_mcLift, hE_mc, hΦσ]
  have hmixed : ¬ ∃ v, Λ σ = proj v := by
    rintro ⟨v, hv⟩
    let a : Fin D := e (Sum.inl ⟨0, by omega⟩)
    let b : Fin D := e (Sum.inl ⟨1, by omega⟩)
    have haa : (Λ σ) (a, a) (a, a) = (((1 / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ)) : ℂ) := by
      rw [hΛσ]
      simp only [mcLift, Matrix.of_apply, true_and, ite_true, Matrix.submatrix_apply, a,
        Equiv.symm_apply_apply, rhoD_inl_entry d hd1, ite_true]
    have hbb : (Λ σ) (b, b) (b, b) = (((1 / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ)) : ℂ) := by
      rw [hΛσ]
      simp only [mcLift, Matrix.of_apply, true_and, ite_true, Matrix.submatrix_apply, b,
        Equiv.symm_apply_apply, rhoD_inl_entry d hd1, ite_true]
    have hab : (Λ σ) (a, a) (b, b) = 0 := by
      rw [hΛσ]
      have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; norm_num at this
      simp only [mcLift, Matrix.of_apply, true_and, ite_true, Matrix.submatrix_apply, a, b,
        Equiv.symm_apply_apply, rhoD_inl_entry d hd1, if_neg h01]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hpos : (((1 / ((d : ℝ) * ((d : ℝ) + 1)) : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hva : v (a, a) ≠ 0 := by
      intro h0
      have h1 := congrFun (congrFun hv (a, a)) (a, a)
      rw [haa] at h1
      simp only [proj, Matrix.of_apply, h0, zero_mul] at h1
      exact hpos h1
    have hvb : v (b, b) ≠ 0 := by
      intro h0
      have h1 := congrFun (congrFun hv (b, b)) (b, b)
      rw [hbb] at h1
      simp only [proj, Matrix.of_apply, h0, zero_mul] at h1
      exact hpos h1
    have h1 := congrFun (congrFun hv (a, a)) (b, b)
    rw [hab] at h1
    simp only [proj, Matrix.of_apply] at h1
    exact mul_ne_zero hva (star_ne_zero.mpr hvb) h1.symm
  have hσ_schmidt : schmidtNumber σ ≤ 2 := by
    apply Nat.sInf_le
    refine ⟨1, fun _ => mcVec ψ₀, ?_, ?_⟩
    · intro _
      rw [schmidtRank_mcVec, coherenceRankVec]
      have hsub : Function.support ψ₀ ⊆ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin D)) := by
        intro k hk
        rw [Function.mem_support] at hk
        by_contra hnot
        have hk2 : ¬ k.val < 2 := by
          intro hlt
          apply hnot
          have h01 : k.val = 0 ∨ k.val = 1 := by omega
          rcases h01 with h0 | h1
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext h1)
        exact hk (hψ₀_neg k hk2)
      calc (Function.support ψ₀).ncard
          ≤ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin D)).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ 2 := by
            rw [Set.ncard_pair (by intro h; have := congrArg Fin.val h; norm_num at this)]
    · simp [σ, proj_mcVec]
  have hΛσ_schmidt : schmidtNumber (Λ σ) = d + 1 := by
    rw [hΛσ, schmidtNumber_mcLift, coherenceNumber_submatrix_equiv, hcoh_rho]
  refine ⟨D, Λ, σ, Or.inr ⟨E, hE_core, fun _ => rfl⟩, hσ_dens, hmixed, ?_⟩
  omega

theorem solution :
    (∀ (D : ℕ) (Λ : QAlgorithms.Superop (Fin D × Fin D) (Fin D × Fin D)), IsMCDC Λ →
      ∀ ψ φ : Fin D × Fin D → ℂ, IsUnitVec ψ → IsUnitVec φ → Λ (proj ψ) = proj φ →
        schmidtRank φ ≤ schmidtRank ψ) ∧
    (∀ N : ℕ, ∃ (D : ℕ) (Λ : QAlgorithms.Superop (Fin D × Fin D) (Fin D × Fin D))
        (σ : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ),
      IsMCDC Λ ∧ QAlgorithms.IsDensityMatrix σ ∧ (¬ ∃ v, Λ σ = proj v) ∧
        schmidtNumber (Λ σ) ≥ schmidtNumber σ + N) :=
  ⟨corollary_2_part1, corollary_2_part2⟩
