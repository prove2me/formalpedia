-- Prove2me | solution 1 for QAdvOpNorm.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:52:23.102403+00:00
-- url     : https://prove2.me/submissions/df7fe7aa-072e-4c81-96a9-eb24a5717873

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Matrix
open scoped ComplexOrder

open QAdvOpNorm

namespace T33Aux

lemma omega_norm (m k : ℕ) : ‖omega m k‖ = 1 := by
  unfold omega
  rw [Complex.norm_exp]
  simp

lemma phaseOp_unitary {Ω : OracleSpace} {Z : Type} [Fintype Z] [DecidableEq Z]
    (q : Z → Ω.X × Fin Ω.m) (H : Ω.F) : Ω.phaseOp q H ∈ Matrix.unitaryGroup Z ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  simp only [OracleSpace.phaseOp, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext z
  simp only [Pi.star_apply]
  have h : ‖Ω.phase H (q z)‖ = 1 := omega_norm _ _
  rw [Complex.star_def, Complex.conj_mul', h]
  simp

lemma runTo_unitary {Ω : OracleSpace} {Z : Type} [Fintype Z] [DecidableEq Z] {t : ℕ}
    (c : QCirc Ω Z t) (hc : c.WF) (H : Ω.F) :
    ∀ k, k ≤ t → c.runTo H k ∈ Matrix.unitaryGroup Z ℂ := by
  intro k
  induction k with
  | zero => intro _; simp only [QCirc.runTo]; exact hc 0 (Nat.zero_le _)
  | succ k ih =>
    intro hk
    simp only [QCirc.runTo]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hc (k + 1) hk) (phaseOp_unitary _ _))
      (ih (by omega))

lemma run_unitary {Ω : OracleSpace} {Z : Type} [Fintype Z] [DecidableEq Z] {t : ℕ}
    (c : QCirc Ω Z t) (hc : c.WF) (H : Ω.F) : c.run H ∈ Matrix.unitaryGroup Z ℂ :=
  runTo_unitary c hc H t le_rfl

section lifts

variable {K L : Type} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

/-- A block-diagonal (controlled) operator on `K × L`. -/
def cl (M : K → Matrix L L ℂ) : Matrix (K × L) (K × L) ℂ :=
  fun r c => if r.1 = c.1 then M r.1 r.2 c.2 else 0

lemma cl_mul (M N : K → Matrix L L ℂ) : cl M * cl N = cl (fun k => M k * N k) := by
  ext r c
  simp only [cl, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : r.1 = c.1
  · rw [if_pos h, Finset.sum_eq_single r.1]
    · simp only [if_true, h]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro l _
    by_cases h1 : r.1 = b
    · rw [if_neg (fun h2 => h (h1.trans h2)), mul_zero]
    · rw [if_neg h1, zero_mul]

lemma cl_conjTranspose (M : K → Matrix L L ℂ) : (cl M)ᴴ = cl (fun k => (M k)ᴴ) := by
  ext r c
  simp only [cl, Matrix.conjTranspose_apply]
  by_cases h : r.1 = c.1
  · rw [if_pos h.symm, if_pos h, h]
  · rw [if_neg (fun h' => h h'.symm), if_neg h, star_zero]

lemma cl_one : cl (fun _ : K => (1 : Matrix L L ℂ)) = 1 := by
  ext r c
  simp only [cl, Matrix.one_apply, Prod.ext_iff]
  by_cases h : r.1 = c.1 <;> simp [h]

lemma cl_unitary (M : K → Matrix L L ℂ) (hM : ∀ k, M k ∈ Matrix.unitaryGroup L ℂ) :
    cl M ∈ Matrix.unitaryGroup (K × L) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, cl_conjTranspose, cl_mul]
  have : (fun k => (M k)ᴴ * M k) = fun _ => (1 : Matrix L L ℂ) := by
    funext k; rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 (hM k)
  rw [this, cl_one]

end lifts

lemma reindex_unitary {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Matrix α α ℂ) (hM : M ∈ Matrix.unitaryGroup α ℂ) :
    Matrix.reindex e e M ∈ Matrix.unitaryGroup β ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hM' : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.1 hM
  simp only [Matrix.reindex_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv]
  rw [← Matrix.star_eq_conjTranspose, hM', Matrix.submatrix_one_equiv]

section sandwich
variable {α R : Type} [Fintype α] [DecidableEq α] [Fintype R]

def Jg (u : R → ℂ) : Matrix (α × R) α ℂ := fun x b => if x.1 = b then u x.2 else 0

lemma Jg_mulVec (u : R → ℂ) (ψ : α → ℂ) : Jg (α := α) u *ᵥ ψ = fun x => ψ x.1 * u x.2 := by
  funext x
  simp only [mulVec, dotProduct, Jg, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

lemma JgH_mul_apply (u : R → ℂ) {β : Type} (M : Matrix (α × R) β ℂ) (a : α) (y : β) :
    ((Jg (α := α) u)ᴴ * M) a y = ∑ r, star (u r) * M (a, r) y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [Jg]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro r _
    simp [Jg, hb]
  · simp

lemma mul_Jg_apply (u : R → ℂ) {β : Type} (M : Matrix β (α × R) ℂ) (y : β) (a : α) :
    (M * Jg (α := α) u) y a = ∑ r, M y (a, r) * u r := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [Jg]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro r _
    simp [Jg, hb]
  · simp

lemma sandwich_apply (u : R → ℂ) (M : Matrix (α × R) (α × R) ℂ) (a a' : α) :
    ((Jg (α := α) u)ᴴ * M * Jg (α := α) u) a a' = ∑ r, ∑ r', star (u r) * M (a, r) (a', r') * u r' := by
  rw [mul_Jg_apply]
  simp_rw [JgH_mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma Jg_isometry (u : R → ℂ) (hu : ∑ r, star (u r) * u r = 1) :
    (Jg (α := α) u)ᴴ * Jg (α := α) u = 1 := by
  ext a a'
  rw [mul_Jg_apply]
  simp only [Matrix.conjTranspose_apply, Jg, Matrix.one_apply]
  by_cases h : a = a'
  · subst h; simpa using hu
  · simp [Ne.symm h, h]

end sandwich

section game

variable {Ω : OracleSpace} (G : Game Ω) {T : ℕ} {A : Type} [Fintype A] [DecidableEq A]

lemma liftG_eq (alg : OnlineAlg G.Pub T A) (X : Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ) :
    liftG G alg X = Matrix.reindex (Equiv.prodAssoc A alg.W (G.C × G.Pub))
      (Equiv.prodAssoc A alg.W (G.C × G.Pub)) (cl (fun _ : A × alg.W => X)) := by
  ext r c
  simp only [liftG, Matrix.reindex_apply, Matrix.submatrix_apply, cl, Equiv.prodAssoc_symm_apply,
    Prod.ext_iff]

lemma liftCtrl_eq (alg : OnlineAlg G.Pub T A) (X : Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)
    (b : A × alg.W → Bool) :
    liftCtrl G alg X b = Matrix.reindex (Equiv.prodAssoc A alg.W (G.C × G.Pub))
      (Equiv.prodAssoc A alg.W (G.C × G.Pub)) (cl (fun aw => if b aw then X else 1)) := by
  ext r c
  simp only [liftCtrl, Matrix.reindex_apply, Matrix.submatrix_apply, cl, Equiv.prodAssoc_symm_apply,
    Prod.ext_iff]
  split_ifs <;> simp_all [Matrix.one_apply, Prod.ext_iff]

/-- The register shuffle `C × (Pub × (A × W)) ≃ A × (W × (C × Pub))`. -/
def shuffleA (alg : OnlineAlg G.Pub T A) :
    G.C × (G.Pub × (A × alg.W)) ≃ A × (alg.W × (G.C × G.Pub)) where
  toFun x := (x.2.2.1, (x.2.2.2, (x.1, x.2.1)))
  invFun y := (y.2.2.1, (y.2.2.2, (y.1, y.2.1)))
  left_inv := by rintro ⟨_, _, _, _⟩; rfl
  right_inv := by rintro ⟨_, _, _, _⟩; rfl

lemma liftA_eq (alg : OnlineAlg G.Pub T A)
    (Y : Matrix (G.Pub × A × alg.W) (G.Pub × A × alg.W) ℂ) :
    liftA G alg Y = Matrix.reindex (shuffleA G alg) (shuffleA G alg) (cl (fun _ : G.C => Y)) := by
  ext r c
  simp only [liftA, Matrix.reindex_apply, Matrix.submatrix_apply, cl]
  rfl

lemma jointU_unitary (hG : G.WF) (alg : OnlineAlg G.Pub T A) (halg : alg.WF) (H : Ω.F) :
    jointU G alg H ∈ Matrix.unitaryGroup (Full G alg) ℂ := by
  have hs := run_unitary G.sample hG.2.1 H
  have hi := run_unitary G.iface hG.2.2.1 H
  have hv := run_unitary G.verify hG.2.2.2 H
  have hadv : ∀ k, k ≤ alg.t → advRunTo G alg H k ∈ Matrix.unitaryGroup (Full G alg) ℂ := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [advRunTo]
      rw [liftA_eq]
      exact reindex_unitary _ _ (cl_unitary _ (fun _ => halg 0 hk))
    | succ k ih =>
      intro hk
      simp only [advRunTo]
      refine Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ ?_) (ih (by omega))
      · rw [liftA_eq]
        exact reindex_unitary _ _ (cl_unitary _ (fun _ => halg (k + 1) hk))
      · rw [liftCtrl_eq]
        refine reindex_unitary _ _ (cl_unitary _ (fun aw => ?_))
        split_ifs
        · exact hi
        · exact Submonoid.one_mem _
  unfold jointU
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ (hadv alg.t le_rfl)) ?_
  · rw [liftG_eq]; exact reindex_unitary _ _ (cl_unitary _ (fun _ => hv))
  · rw [liftG_eq]; exact reindex_unitary _ _ (cl_unitary _ (fun _ => hs))

lemma pulledOp_eq (alg : OnlineAlg G.Pub T A) (H : Ω.F)
    (Pr : Matrix (Full G alg) (Full G alg) ℂ) :
    pulledOp G alg H Pr = (Jg (α := A) (restInit G alg))ᴴ *
      ((jointU G alg H)ᴴ * Pr * jointU G alg H) * Jg (α := A) (restInit G alg) := by
  ext a a'
  rw [sandwich_apply]
  rfl

lemma restInit_norm (hG : G.WF) (alg : OnlineAlg G.Pub T A) :
    ∑ r, star (restInit G alg r) * restInit G alg r = 1 := by
  have h := hG.1
  unfold IsUnitVec at h
  simp only [restInit]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single alg.w0]
  · simp only [if_true]
    have : ∑ y, star (G.init y) * G.init y = ((∑ y, Complex.normSq (G.init y) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    rw [this, h]; simp
  · intro b _ hb; simp [hb]
  · simp

lemma Jm_isometry (hG : G.WF) (alg : OnlineAlg G.Pub T A) :
    (Jg (α := A) (restInit G alg))ᴴ * Jg (α := A) (restInit G alg) = 1 :=
  Jg_isometry _ (restInit_norm G hG alg)

lemma accProj_psd (alg : OnlineAlg G.Pub T A) : (accProj G alg).PosSemidef := by
  unfold accProj
  apply Matrix.PosSemidef.diagonal
  intro r
  simp only [Pi.zero_apply]
  split_ifs <;> simp

lemma rejProj_psd (alg : OnlineAlg G.Pub T A) : (rejProj G alg).PosSemidef := by
  unfold rejProj
  apply Matrix.PosSemidef.diagonal
  intro r
  simp only [Pi.zero_apply]
  split_ifs <;> simp

lemma acc_add_rej (alg : OnlineAlg G.Pub T A) : accProj G alg + rejProj G alg = 1 := by
  unfold accProj rejProj
  rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1; funext r
  split_ifs <;> simp

lemma accProj_idem (alg : OnlineAlg G.Pub T A) :
    (accProj G alg)ᴴ * accProj G alg = accProj G alg := by
  unfold accProj
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1; funext r
  simp only [Pi.star_apply]
  split_ifs <;> simp

lemma rejProj_idem (alg : OnlineAlg G.Pub T A) :
    (rejProj G alg)ᴴ * rejProj G alg = rejProj G alg := by
  unfold rejProj
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1; funext r
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- `E_T` and `E_F`. -/
noncomputable def ET (alg : OnlineAlg G.Pub T A) (H : Ω.F) : Matrix A A ℂ :=
  pulledOp G alg H (accProj G alg)

noncomputable def EF (alg : OnlineAlg G.Pub T A) (H : Ω.F) : Matrix A A ℂ :=
  pulledOp G alg H (rejProj G alg)

lemma pulled_psd (alg : OnlineAlg G.Pub T A) (H : Ω.F) (Pr : Matrix (Full G alg) (Full G alg) ℂ)
    (hPr : Pr.PosSemidef) : (pulledOp G alg H Pr).PosSemidef := by
  rw [pulledOp_eq]
  have := hPr.conjTranspose_mul_mul_same (jointU G alg H * Jg (α := A) (restInit G alg))
  simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using this

lemma ET_add_EF (hG : G.WF) (alg : OnlineAlg G.Pub T A) (halg : alg.WF) (H : Ω.F) :
    ET G alg H + EF G alg H = 1 := by
  unfold ET EF
  rw [pulledOp_eq, pulledOp_eq, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_mul,
    ← Matrix.mul_add, acc_add_rej, Matrix.mul_one]
  have hU := jointU_unitary G hG alg halg H
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU
  rw [hU, Matrix.mul_one, Jm_isometry G hG alg]

lemma ET_eq (alg : OnlineAlg G.Pub T A) (H : Ω.F) :
    ET G alg H = (accProj G alg * jointU G alg H * Jg (α := A) (restInit G alg))ᴴ *
      (accProj G alg * jointU G alg H * Jg (α := A) (restInit G alg)) := by
  unfold ET
  rw [pulledOp_eq]
  have h := accProj_idem G alg
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc (accProj G alg)ᴴ (accProj G alg), h]

lemma qaiMat_eq (alg : OnlineAlg G.Pub T A) (ρ : Matrix A A ℂ) :
    (Matrix.of fun (r c : Full G alg) => ρ r.1 c.1 * restInit G alg r.2 *
      star (restInit G alg c.2)) =
      Jg (α := A) (restInit G alg) * ρ * (Jg (α := A) (restInit G alg))ᴴ := by
  ext r c
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Jg, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, apply_ite star, star_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq']
  ring

lemma purOp_mulVec (alg : OnlineAlg G.Pub T A) {R : Type} [Fintype R] [DecidableEq R]
    (ψ : (Ω.F × A) × R → ℂ) (H : Ω.F) (a : A) (z : R) :
    (tensorId R (purOp G alg) *ᵥ ψ) ((H, a), z) =
      (gameOp G alg H *ᵥ fun a' => ψ ((H, a'), z)) a := by
  simp only [mulVec, dotProduct, tensorId, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single H]
  · refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [Finset.sum_eq_single z]
    · simp [purOp]
    · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero; intro a' _
    apply Finset.sum_eq_zero; intro z' _
    simp [purOp, Ne.symm hb]
  · simp

lemma expect_purOp (alg : OnlineAlg G.Pub T A) {R : Type} [Fintype R] [DecidableEq R]
    (ψ : (Ω.F × A) × R → ℂ) :
    expect (tensorId R (purOp G alg)) ψ =
      ∑ H, ∑ z, star (fun a => ψ ((H, a), z)) ⬝ᵥ (gameOp G alg H *ᵥ fun a => ψ ((H, a), z)) := by
  unfold expect
  rw [dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [purOp_mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl (fun H _ => ?_)
  rw [Finset.sum_comm]
  rfl

lemma star_dot_conj {ι : Type} [Fintype ι] (w : ι → ℂ) :
    star w ⬝ᵥ w = ((normSq w : ℝ) : ℂ) := by
  unfold normSq
  push_cast
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.normSq_eq_conj_mul_self]; rfl

lemma postState_normSq {P : ℕ} (off : Offline Ω A P) (hp : 0 < off.postProb) :
    ∑ H, ∑ z : off.Z × Bool, normSq (fun a => off.postState ((H, a), z)) = 1 := by
  have hs : ∀ x : ℂ, Complex.normSq (x / ((Real.sqrt off.postProb : ℝ) : ℂ)) =
      Complex.normSq x / off.postProb := by
    intro x
    rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt hp.le]
  unfold normSq
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Offline.postState]
  simp only [Bool.true_eq_false, if_false, if_true, map_zero, Finset.sum_const_zero, zero_add, hs]
  simp only [← Finset.sum_div]
  rw [div_eq_one_iff_eq hp.ne']
  unfold Offline.postProb
  refine Finset.sum_congr rfl (fun H _ => ?_)
  rw [Finset.sum_comm]

end game

lemma opNorm_le_one_of_psd {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℂ)
    (h0 : E.PosSemidef) (h1 : (1 - E).PosSemidef) : opNorm E ≤ 1 := by
  unfold opNorm
  have hpos : ∀ X : Matrix ι ι ℂ, X.PosSemidef → 0 ≤ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X := by
    intro X hX
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    exact Matrix.isPositive_toEuclideanLin_iff.2 hX
  rw [CStarAlgebra.norm_le_one_iff_of_nonneg _ (hpos E h0)]
  have := hpos _ h1
  rw [map_sub, map_one] at this
  exact sub_nonneg.1 this

end T33Aux

open T33Aux

theorem solution (Ω : OracleSpace) (G : Game Ω) (hG : G.WF) (T : ℕ) (A : Type) [Fintype A]
    [DecidableEq A] (alg : OnlineAlg G.Pub T A) (halg : alg.WF) :
    (∀ H, (gameOp G alg H).IsHermitian ∧ opNorm (gameOp G alg H) ≤ 1) ∧
    (G.kind = .search → ∀ H, (gameOp G alg H).PosSemidef ∧ (1 - gameOp G alg H).PosSemidef) ∧
    (∀ ρ : Ω.F → Matrix A A ℂ, (∀ H, IsDensity (ρ H)) →
      advOf G.kind (winQAI G alg ρ) =
        ‖(1 / (Fintype.card Ω.F : ℂ)) * ∑ H, Matrix.trace (ρ H * gameOp G alg H)‖) ∧
    (∀ (P : ℕ) (off : Offline Ω A P), off.WF → 0 < off.postProb →
      advOf G.kind (winBF G alg off) =
        ‖expect (tensorId (off.Z × Bool) (purOp G alg)) off.postState‖) := by
  have hETpsd : ∀ H, (ET G alg H).PosSemidef := fun H => pulled_psd G alg H _ (accProj_psd G alg)
  have hEFpsd : ∀ H, (EF G alg H).PosSemidef := fun H => pulled_psd G alg H _ (rejProj_psd G alg)
  have hEF : ∀ H, EF G alg H = 1 - ET G alg H := fun H => by
    rw [← ET_add_EF G hG alg halg H]; abel
  have hETle : ∀ H, (1 - ET G alg H).PosSemidef := fun H => by rw [← hEF H]; exact hEFpsd H
  have hETnorm : ∀ H, opNorm (ET G alg H) ≤ 1 := fun H =>
    opNorm_le_one_of_psd _ (hETpsd H) (hETle H)
  have hcard : (Fintype.card Ω.F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  -- the QAI traces
  have hQAI : ∀ (ρ : Ω.F → Matrix A A ℂ), (∀ H, IsDensity (ρ H)) → ∀ H,
      Matrix.trace (accProj G alg * jointU G alg H *
        (Matrix.of fun (r c : Full G alg) => ρ H r.1 c.1 * restInit G alg r.2 *
          star (restInit G alg c.2)) * (jointU G alg H)ᴴ) =
        Matrix.trace (ρ H * ET G alg H) ∧
      Matrix.trace (ρ H * ET G alg H) = ((Matrix.trace (ρ H * ET G alg H)).re : ℂ) ∧
      0 ≤ (Matrix.trace (ρ H * ET G alg H)).re := by
    intro ρ hρ H
    set B := accProj G alg * jointU G alg H * Jg (α := A) (restInit G alg) with hB
    have hPh : (accProj G alg)ᴴ = accProj G alg := by
      unfold accProj; rw [Matrix.diagonal_conjTranspose]; congr 1; funext r
      simp only [Pi.star_apply]; split_ifs <;> simp
    have hPP : accProj G alg * accProj G alg = accProj G alg := by
      have := accProj_idem G alg; rwa [hPh] at this
    set Y := jointU G alg H * (Jg (α := A) (restInit G alg) * ρ H * (Jg (α := A) (restInit G alg))ᴴ) *
      (jointU G alg H)ᴴ with hY
    have hBY : B * ρ H * Bᴴ = accProj G alg * Y * accProj G alg := by
      rw [hB, hY]; simp only [Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc]
    have h1 : Matrix.trace (accProj G alg * jointU G alg H *
        (Matrix.of fun (r c : Full G alg) => ρ H r.1 c.1 * restInit G alg r.2 *
          star (restInit G alg c.2)) * (jointU G alg H)ᴴ) = Matrix.trace (B * ρ H * Bᴴ) := by
      rw [hBY, qaiMat_eq, Matrix.trace_mul_comm (accProj G alg * Y) (accProj G alg),
        ← Matrix.mul_assoc (accProj G alg) (accProj G alg) Y, hPP, hY]
      simp only [Matrix.mul_assoc]
    have h2 : Matrix.trace (B * ρ H * Bᴴ) = Matrix.trace (ρ H * ET G alg H) := by
      rw [ET_eq, ← hB, Matrix.trace_mul_comm (B * ρ H) Bᴴ, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (Bᴴ * B) (ρ H)]
    have hpsd : (B * ρ H * Bᴴ).PosSemidef := (hρ H).1.mul_mul_conjTranspose_same B
    have h3 := Complex.nonneg_iff.1 hpsd.trace_nonneg
    rw [h2] at h3
    refine ⟨h1.trans h2, ?_, h3.1⟩
    exact Complex.ext (by simp) (by simp [h3.2.symm])
  have hBFq : ∀ H (ψ' : A → ℂ), star ψ' ⬝ᵥ (ET G alg H *ᵥ ψ') =
      ((normSq (accProj G alg *ᵥ (jointU G alg H *ᵥ fun r => ψ' r.1 * restInit G alg r.2)) : ℝ) : ℂ) := by
    intro H ψ'
    rw [ET_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      ← Jg_mulVec (α := A) (restInit G alg) ψ', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact star_dot_conj _
  have hnn : ∀ {ι : Type} [Fintype ι] (v : ι → ℂ), 0 ≤ normSq v := fun v =>
    Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
  rcases hk : G.kind with _ | _
  · -- search game
    have hg : ∀ H, gameOp G alg H = ET G alg H := by intro H; unfold gameOp; rw [hk]; rfl
    refine ⟨fun H => ⟨?_, ?_⟩, fun _ H => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hg]; exact (hETpsd H).isHermitian
    · rw [hg]; exact hETnorm H
    · rw [hg]; exact hETpsd H
    · rw [hg]; exact hETle H
    · intro ρ hρ
      simp only [advOf, winQAI, hg]
      have e1 : ∀ H, (Matrix.trace (accProj G alg * jointU G alg H *
          (Matrix.of fun (r c : Full G alg) => ρ H r.1 c.1 * restInit G alg r.2 *
            star (restInit G alg c.2)) * (jointU G alg H)ᴴ)).re =
          (Matrix.trace (ρ H * ET G alg H)).re := fun H => by rw [(hQAI ρ hρ H).1]
      simp only [e1]
      have e2 : (1 / (Fintype.card Ω.F : ℂ)) * ∑ H, Matrix.trace (ρ H * ET G alg H) =
          (((1 / (Fintype.card Ω.F : ℝ)) * ∑ H, (Matrix.trace (ρ H * ET G alg H)).re : ℝ) : ℂ) := by
        push_cast
        congr 1
        exact Finset.sum_congr rfl (fun H _ => (hQAI ρ hρ H).2.1)
      rw [e2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun H _ => (hQAI ρ hρ H).2.2))
    · intro P off hoff hp
      simp only [advOf, winBF]
      rw [expect_purOp]
      simp only [hg, hBFq]
      rw [show (∑ H, ∑ z : off.Z × Bool, ((normSq (accProj G alg *ᵥ (jointU G alg H *ᵥ
          fun r => off.postState ((H, r.1), z) * restInit G alg r.2)) : ℝ) : ℂ)) =
          ((∑ H, ∑ z : off.Z × Bool, normSq (accProj G alg *ᵥ (jointU G alg H *ᵥ
          fun r => off.postState ((H, r.1), z) * restInit G alg r.2)) : ℝ) : ℂ) by push_cast; rfl]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact Finset.sum_nonneg (fun H _ => Finset.sum_nonneg (fun z _ => hnn _))
  · -- decision game
    have hg0 : ∀ H, gameOp G alg H = (1 / 2 : ℂ) • (ET G alg H - EF G alg H) := by
      intro H; unfold gameOp; rw [hk]; rfl
    have hg : ∀ H, gameOp G alg H = ET G alg H - (1 / 2 : ℂ) • (1 : Matrix A A ℂ) := by
      intro H; rw [hg0, hEF H]; module
    have hEFnorm : ∀ H, opNorm (EF G alg H) ≤ 1 := fun H =>
      opNorm_le_one_of_psd _ (hEFpsd H) (by rw [hEF H, sub_sub_cancel]; exact hETpsd H)
    refine ⟨fun H => ⟨?_, ?_⟩, (fun h => absurd h (by decide)), ?_, ?_⟩
    · rw [hg]
      have hh := (hETpsd H).isHermitian
      unfold Matrix.IsHermitian at hh ⊢
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hh]
      congr 1
      congr 1
      simp
    · rw [hg0]
      unfold opNorm at hETnorm hEFnorm ⊢
      rw [map_smul, map_sub, norm_smul]
      have h1 := norm_sub_le (Matrix.toEuclideanCLM (n := A) (𝕜 := ℂ) (ET G alg H))
        (Matrix.toEuclideanCLM (n := A) (𝕜 := ℂ) (EF G alg H))
      have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
      rw [h2]
      nlinarith [hETnorm H, hEFnorm H]
    · intro ρ hρ
      simp only [advOf, winQAI, hg]
      have e1 : ∀ H, (Matrix.trace (accProj G alg * jointU G alg H *
          (Matrix.of fun (r c : Full G alg) => ρ H r.1 c.1 * restInit G alg r.2 *
            star (restInit G alg c.2)) * (jointU G alg H)ᴴ)).re =
          (Matrix.trace (ρ H * ET G alg H)).re := fun H => by rw [(hQAI ρ hρ H).1]
      simp only [e1]
      have e3 : ∀ H, Matrix.trace (ρ H * (ET G alg H - (1 / 2 : ℂ) • (1 : Matrix A A ℂ))) =
          (((Matrix.trace (ρ H * ET G alg H)).re - 1 / 2 : ℝ) : ℂ) := by
        intro H
        have ht := (hQAI ρ hρ H).2.1
        rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
          (hρ H).2, smul_eq_mul, mul_one]
        push_cast
        conv_lhs => rw [ht]
      simp only [e3]
      have e2 : (1 / (Fintype.card Ω.F : ℂ)) *
          ∑ H, ((((Matrix.trace (ρ H * ET G alg H)).re - 1 / 2 : ℝ)) : ℂ) =
          ((1 / (Fintype.card Ω.F : ℝ) * ∑ H, (Matrix.trace (ρ H * ET G alg H)).re - 1 / 2 : ℝ) : ℂ) := by
        have hc : (Fintype.card Ω.F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        push_cast
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
      rw [e2, Complex.norm_real, Real.norm_eq_abs]
    · intro P off hoff hp
      simp only [advOf, winBF]
      rw [expect_purOp]
      simp only [hg, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, hBFq, star_dot_conj, smul_eq_mul]
      simp only [Finset.sum_sub_distrib]
      simp only [← Finset.mul_sum]
      have hn := postState_normSq off hp
      rw [show (∑ H, ∑ z : off.Z × Bool, ((normSq fun a => off.postState ((H, a), z) : ℝ) : ℂ)) =
          ((∑ H, ∑ z : off.Z × Bool, normSq fun a => off.postState ((H, a), z) : ℝ) : ℂ) by
          push_cast; rfl, hn]
      rw [show (∑ H, ∑ z : off.Z × Bool, ((normSq (accProj G alg *ᵥ (jointU G alg H *ᵥ
          fun r => off.postState ((H, r.1), z) * restInit G alg r.2)) : ℝ) : ℂ)) =
          ((∑ H, ∑ z : off.Z × Bool, normSq (accProj G alg *ᵥ (jointU G alg H *ᵥ
          fun r => off.postState ((H, r.1), z) * restInit G alg r.2)) : ℝ) : ℂ) by push_cast; rfl]
      rw [show ((∑ H, ∑ z : off.Z × Bool, normSq (accProj G alg *ᵥ (jointU G alg H *ᵥ
          fun r => off.postState ((H, r.1), z) * restInit G alg r.2)) : ℝ) : ℂ) -
          (1 / 2 : ℂ) * ((1 : ℝ) : ℂ) = (((∑ H, ∑ z : off.Z × Bool, normSq (accProj G alg *ᵥ
          (jointU G alg H *ᵥ fun r => off.postState ((H, r.1), z) * restInit G alg r.2))) - 1 / 2 : ℝ) : ℂ) by
          push_cast; ring]
      rw [Complex.norm_real, Real.norm_eq_abs]
