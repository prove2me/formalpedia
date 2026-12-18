-- Prove2me | solution 1 for TriangleMagic.eq_C1_C3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:21:24.925859+00:00
-- url     : https://prove2.me/submissions/337972cf-2d61-44e9-aea4-4dfff8c92158

import Mathlib
import Definitions.hex_a8.hex_a2.Def_TriangleMagic_BoundaryState

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace EC13aux

open QThermalClassical TriangleMagic Matrix

section tensor

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Product vector `⊗_q v_q`. -/
def tensorVec (v : Q → Bool → ℂ) : (Q → Bool) → ℂ := fun x => ∏ q, v q (x q)

lemma tensorOp_mul (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun q => M q * N q) := by
  ext a b
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tensorOp_mulVec (M : Q → Matrix Bool Bool ℂ) (v : Q → Bool → ℂ) :
    tensorOp M *ᵥ tensorVec v = tensorVec (fun q => M q *ᵥ v q) := by
  ext a
  simp only [tensorOp, tensorVec, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tensorOp_one : tensorOp (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, a q ≠ b q := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma tensorOp_trace (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorOp, Matrix.of_apply]
  rw [Fintype.prod_sum]

lemma tensorOp_smul (c : Q → ℂ) (M : Q → Matrix Bool Bool ℂ) :
    tensorOp (fun q => c q • M q) = (∏ q, c q) • tensorOp M := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma proj_tensorVec (v : Q → Bool → ℂ) :
    proj (tensorVec v) = tensorOp (fun q => proj (v q)) := by
  ext a b
  simp only [proj, tensorVec, tensorOp, Matrix.vecMulVec_apply, Matrix.of_apply, Pi.star_apply,
    star_prod, Finset.prod_mul_distrib]

lemma sum_tensorOp (f : Q → Bool → Matrix Bool Bool ℂ) :
    ∑ o : Q → Bool, tensorOp (fun q => f q (o q)) = tensorOp (fun q => ∑ b, f q b) := by
  ext a c
  simp only [tensorOp, Matrix.sum_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]

lemma norm_tensorVec (v : Q → Bool → ℂ) :
    ∑ x, ‖tensorVec v x‖ ^ 2 = ∏ q, ∑ b, ‖v q b‖ ^ 2 := by
  simp only [tensorVec, norm_prod, ← Finset.prod_pow]
  rw [Fintype.prod_sum]

end tensor

section qubit

/-- `1/√2` as a complex number. -/
noncomputable def sq2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

lemma sq2_mul : sq2 * sq2 = 1 / 2 := by
  unfold sq2
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast; ring

lemma sq2_sq : sq2 ^ 2 = 1 / 2 := by rw [sq, sq2_mul]

lemma sq2_norm : ‖sq2‖ ^ 2 = 1 / 2 := by
  unfold sq2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma star_sq2 : star sq2 = sq2 := by unfold sq2; rw [Complex.star_def, Complex.conj_ofReal]

/-- The measured Pauli at a site: `Z` for the identity letter. -/
def bb (b : Fin 4) : Fin 4 := if b = 0 then 3 else b

/-- Eigenvectors of the single-qubit Paulis (`o = false`: eigenvalue `+1`). -/
noncomputable def ev1 (b : Fin 4) (o : Bool) : Bool → ℂ := fun x =>
  if b = 1 then (if x then (if o then -sq2 else sq2) else sq2)
  else if b = 2 then (if x then (if o then -(Complex.I * sq2) else Complex.I * sq2) else sq2)
  else (if x = o then 1 else 0)

/-- The eigenvalue sign. -/
def sg (o : Bool) : ℂ := if o then -1 else 1

lemma eig1 (b : Fin 4) (o : Bool) : pauli1 (bb b) *ᵥ ev1 b o = sg o • ev1 b o := by
  ext x
  fin_cases b <;> cases o <;> cases x <;>
    simp [bb, pauli1, ev1, sg, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.mulVec, dotProduct, Fintype.sum_bool] <;> ring_nf <;> simp [Complex.I_sq]

lemma unit1 (b : Fin 4) (o : Bool) : ∑ x, ‖ev1 b o x‖ ^ 2 = 1 := by
  fin_cases b <;> cases o <;> simp [ev1, Fintype.sum_bool, sq2_norm] <;> norm_num

lemma compl1 (b : Fin 4) : ∑ o, proj (ev1 b o) = 1 := by
  ext x y
  fin_cases b <;> cases x <;> cases y <;>
    simp [proj, ev1, Fintype.sum_bool, Matrix.vecMulVec_apply, star_sq2, sq2_mul] <;>
    ring_nf <;> simp [sq2_mul, sq2_sq, Complex.I_sq] <;> ring_nf

lemma spec1 (b : Fin 4) : ∑ o, sg o • proj (ev1 b o) = pauli1 (bb b) := by
  ext x y
  fin_cases b <;> cases x <;> cases y <;>
    simp [proj, ev1, sg, bb, pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Fintype.sum_bool, Matrix.vecMulVec_apply, star_sq2, sq2_mul] <;>
    ring_nf <;> simp [sq2_mul, sq2_sq, Complex.I_sq] <;> ring_nf

lemma sq1 (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  ext x y
  fin_cases a <;> cases x <;> cases y <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
      Fintype.sum_bool]

lemma tr1 (a : Fin 4) : (pauli1 a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace,
      Fintype.sum_bool] <;> norm_num

lemma trmul1 (a a' : Fin 4) : (pauli1 a * pauli1 a').trace = if a = a' then 2 else 0 := by
  fin_cases a <;> fin_cases a' <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace,
      Matrix.mul_apply, Fintype.sum_bool] <;> norm_num

lemma complP (i j k l : Bool) :
    ∑ a : Fin 4, pauli1 a i j * pauli1 a k l = if i = l ∧ j = k then 2 else 0 := by
  rw [Fin.sum_univ_four]
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ] <;> norm_num

lemma herm1 (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  ext x y
  fin_cases a <;> cases x <;> cases y <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.conjTranspose_apply]

lemma sg_sq (o : Bool) : sg o * sg o = 1 := by cases o <;> simp [sg]

lemma bb_ne (b : Fin 4) : bb b ≠ 0 := by fin_cases b <;> simp [bb]

lemma bb_of_ne (b : Fin 4) (hb : b ≠ 0) : bb b = b := by simp [bb, hb]

end qubit

section pauliops

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma pauliOp_apply (P : Q → Fin 4) (x y : Q → Bool) :
    pauliOp P x y = ∏ q, pauli1 (P q) (x q) (y q) := rfl

lemma pauliOp_zero : pauliOp (0 : Q → Fin 4) = 1 := by
  unfold pauliOp
  have : (fun q : Q => pauli1 ((0 : Q → Fin 4) q)) = fun _ => (1 : Matrix Bool Bool ℂ) := by
    funext q; simp [pauli1]
  rw [this, tensorOp_one]

lemma pauli_herm (P : Q → Fin 4) : (pauliOp P)ᴴ = pauliOp P := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pauliOp_apply, star_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have := congrFun (congrFun (herm1 (P q)) (a q)) (b q)
  rw [Matrix.conjTranspose_apply] at this
  exact this


lemma pauliOp_mul_self (w : Q → Fin 4) : pauliOp w * pauliOp w = 1 := by
  unfold pauliOp
  rw [tensorOp_mul]
  have : (fun q => pauli1 (w q) * pauli1 (w q)) = fun _ => (1 : Matrix Bool Bool ℂ) := by
    funext q; exact sq1 _
  rw [this, tensorOp_one]

/-- The four unit phases. -/
def U4 : Set ℂ := {1, -1, Complex.I, -Complex.I}

lemma U4_mul {u v : ℂ} (hu : u ∈ U4) (hv : v ∈ U4) : u * v ∈ U4 := by
  simp only [U4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ⊢
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    simp [Complex.I_mul_I]

lemma U4_one : (1 : ℂ) ∈ U4 := by simp [U4]

lemma U4_Ipow (j : ℕ) : Complex.I ^ j ∈ U4 := by
  induction j with
  | zero => simp [U4]
  | succ k ih => rw [pow_succ]; exact U4_mul ih (by simp [U4])

lemma pauli1_entry (a : Fin 4) (u v : Bool) : pauli1 a u v = 0 ∨ pauli1 a u v ∈ U4 := by
  fin_cases a <;> cases u <;> cases v <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, U4]

/-- `σ_a(u, v) ≠ 0` forces `v` from `u`. -/
lemma pauli1_unique (a : Fin 4) (u v v' : Bool) (h : pauli1 a u v ≠ 0) (h' : pauli1 a u v' ≠ 0) :
    v = v' := by
  fin_cases a <;> cases u <;> cases v <;> cases v' <;>
    simp_all [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]

lemma pauliOp_entry (w : Q → Fin 4) (y x : Q → Bool) (h : pauliOp w y x ≠ 0) :
    pauliOp w y x ∈ U4 := by
  rw [pauliOp_apply] at h ⊢
  have hall : ∀ q ∈ (Finset.univ : Finset Q), pauli1 (w q) (y q) (x q) ∈ U4 := by
    intro q _
    rcases pauli1_entry (w q) (y q) (x q) with h0 | h1
    · exact absurd (Finset.prod_eq_zero (Finset.mem_univ q) h0) h
    · exact h1
  clear h
  have gen : ∀ t : Finset Q, (∀ q ∈ t, pauli1 (w q) (y q) (x q) ∈ U4) →
      ∏ q ∈ t, pauli1 (w q) (y q) (x q) ∈ U4 := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp [U4]
    | insert q t hq ih =>
      intro hh
      rw [Finset.prod_insert hq]
      exact U4_mul (hh q (Finset.mem_insert_self _ _))
        (ih fun q' hq' => hh q' (Finset.mem_insert_of_mem hq'))
  exact gen _ hall

lemma pauliOp_unique (w : Q → Fin 4) (y x z : Q → Bool) (h : pauliOp w y x ≠ 0)
    (h' : pauliOp w y z ≠ 0) : z = x := by
  rw [pauliOp_apply] at h h'
  funext q
  have h1 : pauli1 (w q) (y q) (x q) ≠ 0 := fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ q) h0)
  have h2 : pauli1 (w q) (y q) (z q) ≠ 0 := fun h0 => h' (Finset.prod_eq_zero (Finset.mem_univ q) h0)
  exact pauli1_unique _ _ _ _ h2 h1

lemma pauliOp_trace (w : Q → Fin 4) (hw : w ≠ 0) : (pauliOp w).trace = 0 := by
  obtain ⟨q, hq⟩ : ∃ q, w q ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  unfold pauliOp
  rw [tensorOp_trace]
  exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [tr1, if_neg hq])

end pauliops

section group

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma pg_mul_star {g : Op Q} (hg : g ∈ pauliGroup Q) : star g * g = 1 := by
  obtain ⟨j, w, rfl⟩ := hg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, pauli_herm, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, pauliOp_mul_self]
  have : star (Complex.I ^ (j : ℕ)) * Complex.I ^ (j : ℕ) = 1 := by
    rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]; simp
  rw [this, one_smul]

lemma pg_sq {g : Op Q} (hg : g ∈ pauliGroup Q) : ∃ c : ℂ, c * c = 1 ∧ g * g = c • 1 := by
  obtain ⟨j, w, rfl⟩ := hg
  refine ⟨Complex.I ^ (j : ℕ) * Complex.I ^ (j : ℕ), ?_, ?_⟩
  · rw [← mul_pow, Complex.I_mul_I, ← mul_pow]
    rw [show ((-1 : ℂ) * -1) = 1 by ring, one_pow]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliOp_mul_self]

lemma pg_star_mem {S : Set (Op Q)} (hS : S ⊆ pauliGroup Q)
    (hmul : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S) {g : Op Q} (hg : g ∈ S) : star g ∈ S := by
  obtain ⟨c, hc, hgg⟩ := pg_sq (hS hg)
  have h1 := pg_mul_star (hS hg)
  -- star g = g * g * g
  have : star g = g * (g * g) := by
    have e : star g = star g * (g * g * (g * g)) := by
      rw [hgg, Matrix.smul_mul, Matrix.one_mul, smul_smul, hc, one_smul, Matrix.mul_one]
    calc star g = star g * (g * g * (g * g)) := e
      _ = (star g * g) * (g * (g * g)) := by simp only [Matrix.mul_assoc]
      _ = g * (g * g) := by rw [h1, Matrix.one_mul]
  rw [this]
  exact hmul _ hg _ (hmul _ hg _ hg)

lemma pauliGroup_finite : (pauliGroup Q).Finite := by
  have : pauliGroup Q = Set.range (fun p : Fin 4 × (Q → Fin 4) => Complex.I ^ (p.1 : ℕ) • pauliOp p.2) := by
    ext M; simp only [pauliGroup, Set.mem_setOf_eq, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨j, w, rfl⟩; exact ⟨j, w, rfl⟩
    · rintro ⟨j, w, rfl⟩; exact ⟨j, w, rfl⟩
  rw [this]; exact Set.finite_range _

lemma pg_entry {g : Op Q} (hg : g ∈ pauliGroup Q) (y x : Q → Bool) (h : g y x ≠ 0) : g y x ∈ U4 := by
  obtain ⟨j, w, rfl⟩ := hg
  simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
  have hw : pauliOp w y x ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
  exact U4_mul (U4_Ipow _) (pauliOp_entry w y x hw)

lemma pg_unique {g : Op Q} (hg : g ∈ pauliGroup Q) (y x z : Q → Bool) (h : g y x ≠ 0)
    (h' : g y z ≠ 0) : z = x := by
  obtain ⟨j, w, rfl⟩ := hg
  simp only [Matrix.smul_apply, smul_eq_mul] at h h'
  exact pauliOp_unique w y x z (fun h0 => h (by rw [h0, mul_zero])) (fun h0 => h' (by rw [h0, mul_zero]))

/-- The data of a stabilizer group. -/
structure StabData (S : Set (Op Q)) : Prop where
  sub : S ⊆ pauliGroup Q
  one : (1 : Op Q) ∈ S
  mul : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S
  neg : (-1 : Op Q) ∉ S

lemma trace_ne_one {S : Set (Op Q)} (hS : StabData S) {g : Op Q} (hg : g ∈ S) (hne : g ≠ 1) :
    g.trace = 0 := by
  obtain ⟨j, w, hgw⟩ := hS.sub hg
  by_cases hw : w = 0
  · exfalso
    rw [hw, pauliOp_zero] at hgw
    have hgg := hS.mul g hg g hg
    have e : ∀ c : ℂ, c * c = -1 → (c • (1 : Op Q)) * (c • 1) = -1 := by
      intro c hc
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, hc, neg_one_smul]
    fin_cases j
    · simp at hgw; exact hne hgw
    · apply hS.neg
      have hgw' : g = Complex.I ^ (1 : ℕ) • (1 : Op Q) := hgw
      rw [hgw', e _ (by simp [Complex.I_mul_I])] at hgg; exact hgg
    · apply hS.neg; rw [hgw] at hg; simp [pow_two, Complex.I_mul_I] at hg; simpa using hg
    · apply hS.neg
      have hgw' : g = Complex.I ^ (3 : ℕ) • (1 : Op Q) := hgw
      have h6 : Complex.I ^ (3 : ℕ) * Complex.I ^ (3 : ℕ) = -1 := by
        rw [← pow_add]; norm_num [pow_succ, Complex.I_mul_I]
      rw [hgw', e _ h6] at hgg; exact hgg
  · rw [hgw, Matrix.trace_smul, pauliOp_trace w hw, smul_zero]

end group

section projector

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma reindex_left {SF : Finset (Op Q)} (hsub : ∀ g ∈ SF, g ∈ pauliGroup Q)
    (hmul : ∀ g ∈ SF, ∀ h ∈ SF, g * h ∈ SF) {g1 : Op Q} (hg1 : g1 ∈ SF) (F : Op Q → Op Q) :
    ∑ h ∈ SF, F (g1 * h) = ∑ g ∈ SF, F g := by
  have hinj : Set.InjOn (fun h => g1 * h) SF := by
    intro h _ h' _ hh
    have := congrArg (fun M => star g1 * M) hh
    simp only [← Matrix.mul_assoc, pg_mul_star (hsub g1 hg1), Matrix.one_mul] at this
    exact this
  have himg : SF.image (fun h => g1 * h) = SF := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
      exact hmul _ hg1 _ hh
    · rw [Finset.card_image_of_injOn hinj]
  rw [← Finset.sum_image hinj, himg]

lemma reindex_left' {SF : Finset (Op Q)} (hsub : ∀ g ∈ SF, g ∈ pauliGroup Q)
    (hmul : ∀ g ∈ SF, ∀ h ∈ SF, g * h ∈ SF) {g1 : Op Q} (hg1 : g1 ∈ SF) (F : Op Q → ℂ) :
    ∑ h ∈ SF, F (g1 * h) = ∑ g ∈ SF, F g := by
  have hinj : Set.InjOn (fun h => g1 * h) SF := by
    intro h _ h' _ hh
    have := congrArg (fun M => star g1 * M) hh
    simp only [← Matrix.mul_assoc, pg_mul_star (hsub g1 hg1), Matrix.one_mul] at this
    exact this
  have himg : SF.image (fun h => g1 * h) = SF := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
      exact hmul _ hg1 _ hh
    · rw [Finset.card_image_of_injOn hinj]
  rw [← Finset.sum_image hinj, himg]

lemma reindex_star {SF : Finset (Op Q)} (hstar : ∀ g ∈ SF, star g ∈ SF) (F : Op Q → Op Q) :
    ∑ g ∈ SF, F (star g) = ∑ g ∈ SF, F g := by
  have hinj : Set.InjOn (fun h : Op Q => star h) (SF : Set (Op Q)) := by
    intro h _ h' _ hh
    have hh' : star h = star h' := hh
    exact star_injective hh'
  have himg : SF.image (fun h => star h) = SF := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
      exact hstar _ hh
    · rw [Finset.card_image_of_injOn hinj]
  rw [← Finset.sum_image hinj, himg]

/-- The stabilizer projector identity: `|ψ⟩⟨ψ| = 2⁻ⁿ Σ_{g ∈ S} g`. -/
lemma stab_proj {ψ : (Q → Bool) → ℂ} (hψ : IsStabilizerState ψ) :
    ∃ SF : Finset (Op Q), (∀ g ∈ SF, g ∈ pauliGroup Q) ∧ (∀ g ∈ SF, ∀ h ∈ SF, g * h ∈ SF) ∧
      (Fintype.card (Q → Bool) : ℂ) ≠ 0 ∧
      proj ψ = ((Fintype.card (Q → Bool) : ℂ))⁻¹ • ∑ g ∈ SF, g := by
  obtain ⟨hunit, S, hS, h1, hmul, hcomm, hneg, hcard, hfix⟩ := hψ
  have hfin : S.Finite := pauliGroup_finite.subset hS
  set SF := hfin.toFinset with hSF
  have hmemF : ∀ g, g ∈ SF ↔ g ∈ S := fun g => Set.Finite.mem_toFinset hfin
  have hsubF : ∀ g ∈ SF, g ∈ pauliGroup Q := fun g hg => hS ((hmemF g).mp hg)
  have hmulF : ∀ g ∈ SF, ∀ h ∈ SF, g * h ∈ SF := fun g hg h hh =>
    (hmemF _).mpr (hmul g ((hmemF g).mp hg) h ((hmemF h).mp hh))
  have hstarF : ∀ g ∈ SF, star g ∈ SF := fun g hg =>
    (hmemF _).mpr (pg_star_mem hS hmul ((hmemF g).mp hg))
  have h1F : (1 : Op Q) ∈ SF := (hmemF 1).mpr h1
  have hcardF : (SF.card : ℂ) = (Fintype.card (Q → Bool) : ℂ) := by
    have : SF.card = 2 ^ Fintype.card Q := by
      rw [← hcard, Set.ncard_eq_toFinset_card S hfin]
    rw [this, Fintype.card_fun, Fintype.card_bool]
  have hd0 : (Fintype.card (Q → Bool) : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos).ne'
  have hSD : StabData S := ⟨hS, h1, hmul, hneg⟩
  refine ⟨SF, hsubF, hmulF, hd0, ?_⟩
  set c : ℂ := (Fintype.card (Q → Bool) : ℂ) with hc
  set PP := ∑ g ∈ SF, g with hPP
  have hPPPP : PP * PP = c • PP := by
    rw [hPP, Finset.sum_mul]
    have : ∀ g ∈ SF, g * ∑ h ∈ SF, h = ∑ h ∈ SF, h := by
      intro g hg
      rw [Finset.mul_sum]
      exact reindex_left hsubF hmulF hg (fun M => M)
    rw [Finset.sum_congr rfl this, Finset.sum_const, ← hcardF]
    rw [Nat.cast_smul_eq_nsmul]
  have hPPH : PPᴴ = PP := by
    rw [hPP, Matrix.conjTranspose_sum]
    exact reindex_star hstarF (fun M => M)
  have hPPψ : PP *ᵥ ψ = c • ψ := by
    rw [hPP, Matrix.sum_mulVec]
    have : ∀ g ∈ SF, g *ᵥ ψ = ψ := fun g hg => hfix g ((hmemF g).mp hg)
    rw [Finset.sum_congr rfl this, Finset.sum_const, ← hcardF, Nat.cast_smul_eq_nsmul]
  have hPPtr : PP.trace = c := by
    rw [hPP, Matrix.trace_sum, Finset.sum_eq_single (1 : Op Q)]
    · rw [Matrix.trace_one]
    · intro g hg hne; exact trace_ne_one hSD ((hmemF g).mp hg) hne
    · intro h; exact absurd h1F h
  set P' := c⁻¹ • PP with hP'
  have hP'P' : P' * P' = P' := by
    rw [hP', Matrix.smul_mul, Matrix.mul_smul, hPPPP, smul_smul, smul_smul]
    congr 1; field_simp
  have hP'H : P'ᴴ = P' := by
    rw [hP', Matrix.conjTranspose_smul, hPPH]
    congr 1; rw [hc]; simp
  have hP'ψ : P' *ᵥ ψ = ψ := by
    rw [hP', Matrix.smul_mulVec, hPPψ, smul_smul, inv_mul_cancel₀ hd0, one_smul]
  have hP'tr : P'.trace = 1 := by
    rw [hP', Matrix.trace_smul, hPPtr, smul_eq_mul, inv_mul_cancel₀ hd0]
  -- `P' = |ψ⟩⟨ψ|`
  have hnorm : star ψ ⬝ᵥ ψ = 1 := by
    have : star ψ ⬝ᵥ ψ = ((∑ a, ‖ψ a‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply]; push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    rw [this, hunit]; simp
  have hA : proj ψ * P' = proj ψ := by
    unfold proj
    rw [Matrix.vecMulVec_mul]
    congr 1
    have := Matrix.star_mulVec P' ψ
    rw [hP'ψ, hP'H] at this
    exact this.symm
  have hB : P' * proj ψ = proj ψ := by
    unfold proj; rw [Matrix.mul_vecMulVec, hP'ψ]
  have hC : proj ψ * proj ψ = proj ψ := by
    unfold proj; rw [Matrix.vecMulVec_mul_vecMulVec, hnorm, one_smul]
  have hprojH : (proj ψ)ᴴ = proj ψ := by
    unfold proj; rw [Matrix.conjTranspose_vecMulVec, star_star]
  have hprojtr : (proj ψ).trace = 1 := by
    unfold proj; rw [Matrix.trace_vecMulVec]
    rw [← hnorm, dotProduct_comm]
  set R := P' - proj ψ with hR
  have hRR : R * R = R := by
    rw [hR, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP'P', hA, hB, hC]; abel
  have hRH : Rᴴ = R := by rw [hR, Matrix.conjTranspose_sub, hP'H, hprojH]
  have hRtr : R.trace = 0 := by rw [hR, Matrix.trace_sub, hP'tr, hprojtr, sub_self]
  have hR0 : R = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [hRH, hRR, hRtr]
  have : P' = proj ψ := sub_eq_zero.mp hR0
  rw [← this]

/-- Two nonzero amplitudes of a stabilizer state differ by a phase in `{±1, ±i}`. -/
lemma amp_rel {ψ : (Q → Bool) → ℂ} (hψ : IsStabilizerState ψ) (x y : Q → Bool) (hx : ψ x ≠ 0)
    (hy : ψ y ≠ 0) : ∃ u ∈ U4, ψ y = u * ψ x := by
  obtain ⟨SF, hsub, hmul, hd0, hproj⟩ := stab_proj hψ
  set c : ℂ := (Fintype.card (Q → Bool) : ℂ) with hc
  have hent : ∀ a b, ψ a * star (ψ b) = c⁻¹ * ∑ g ∈ SF, g a b := by
    intro a b
    have := congrFun (congrFun hproj a) b
    simp only [proj, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul] at this
    exact this
  have hSig : ∑ g ∈ SF, g y x ≠ 0 := by
    intro h0
    have := hent y x
    rw [h0, mul_zero] at this
    exact mul_ne_zero hy (star_ne_zero.mpr hx) this
  obtain ⟨g1, hg1, hg1ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSig
  have hsum : ∑ g ∈ SF, g y x = g1 y x * ∑ h ∈ SF, h x x := by
    rw [← reindex_left' hsub hmul hg1 (fun M => M y x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single x]
    · intro z _ hz
      by_cases hz' : g1 y z = 0
      · rw [hz', zero_mul]
      · exact absurd (pg_unique (hsub g1 hg1) y x z hg1ne hz') hz
    · intro h'; exact absurd (Finset.mem_univ _) h'
  refine ⟨g1 y x, pg_entry (hsub g1 hg1) y x hg1ne, ?_⟩
  have h2 : ψ y * star (ψ x) = g1 y x * ψ x * star (ψ x) := by
    rw [hent y x, hsum, mul_assoc (g1 y x), hent x x]
    ring
  have hsx : star (ψ x) ≠ 0 := star_ne_zero.mpr hx
  exact mul_right_cancel₀ hsx h2

end projector

section block

variable {n : ℕ} [NeZero n]

/-- Configurations whose qubits other than `0` are all `0`. -/
def cnd (x : Fin n → Bool) : Prop := ∀ i : Fin n, i ≠ 0 → x i = false

instance (x : Fin n → Bool) : Decidable (cnd x) := by unfold cnd; infer_instance

/-- `|u⟩ ⊗ |0^{n-1}⟩` as a configuration. -/
def xb (u : Bool) : Fin n → Bool := fun i => if i = 0 then u else false

lemma xb_cnd (u : Bool) : cnd (xb (n := n) u) := by
  intro i hi; simp [xb, hi]

lemma xb_zero (u : Bool) : xb (n := n) u 0 = u := by simp [xb]

lemma cnd_eq (x : Fin n → Bool) (h : cnd x) : x = xb (x 0) := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [xb]
  · simp [xb, hi, h i hi]

lemma xb_ne : xb (n := n) false ≠ xb true := by
  intro h; have := congrFun h 0; simp [xb] at this

lemma sum_cnd (f : (Fin n → Bool) → ℂ) :
    ∑ x, (if cnd x then f x else 0) = f (xb false) + f (xb true) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have : (Finset.univ.filter fun x : Fin n → Bool => cnd x) = {xb false, xb true} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h; rw [cnd_eq x h]; cases x 0 <;> simp
    · rintro (rfl | rfl) <;> exact xb_cnd _
  rw [this, Finset.sum_pair xb_ne]

lemma embed_apply (A : Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    embedFirst A x y = if cnd x then (if cnd y then A (x 0) (y 0) else 0) else 0 := by
  unfold embedFirst
  simp only [Matrix.of_apply]
  rw [← ite_and]
  exact if_congr Iff.rfl rfl rfl

lemma trace_embed_mul (A : Matrix Bool Bool ℂ) (M : Mat n) :
    (embedFirst A * M).trace = ∑ u, ∑ v, A u v * M (xb v) (xb u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, embed_apply]
  have e : ∀ x : Fin n → Bool, ∑ y, (if cnd x then (if cnd y then A (x 0) (y 0) else 0) else 0) * M y x =
      if cnd x then (A (x 0) false * M (xb false) x + A (x 0) true * M (xb true) x) else 0 := by
    intro x
    by_cases hx : cnd x
    · simp only [if_pos hx]
      have := sum_cnd (fun y => A (x 0) (y 0) * M y x)
      simp only [xb_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    · simp [hx]
  simp only [e]
  rw [sum_cnd]
  simp only [xb_zero, Fintype.sum_bool]
  ring

lemma trace_embed_embed (A B : Matrix Bool Bool ℂ) :
    (embedFirst (n := n) A * embedFirst B).trace = (A * B).trace := by
  rw [trace_embed_mul]
  simp only [embed_apply, xb_cnd, if_true, xb_zero, Matrix.trace, Matrix.diag, Matrix.mul_apply]

lemma quad_embed (A : Matrix Bool Bool ℂ) (v : (Fin n → Bool) → ℂ) :
    star v ⬝ᵥ (embedFirst A *ᵥ v) = star (fun u => v (xb u)) ⬝ᵥ (A *ᵥ fun u => v (xb u)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, embed_apply]
  have e : ∀ x : Fin n → Bool, star (v x) * ∑ y, (if cnd x then (if cnd y then A (x 0) (y 0) else 0) else 0) * v y =
      if cnd x then star (v x) * (A (x 0) false * v (xb false) + A (x 0) true * v (xb true)) else 0 := by
    intro x
    by_cases hx : cnd x
    · simp only [if_pos hx]
      congr 1
      have := sum_cnd (fun y => A (x 0) (y 0) * v y)
      simp only [xb_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    · simp [hx]
  simp only [e]
  rw [sum_cnd]
  simp only [xb_zero, Fintype.sum_bool]
  ring

lemma embed_herm (A : Matrix Bool Bool ℂ) (hA : A.IsHermitian) : (embedFirst (n := n) A).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, embed_apply]
  by_cases hx : cnd x <;> by_cases hy : cnd y <;> simp [hx, hy]
  have := congrFun (congrFun hA.eq (x 0)) (y 0)
  simpa [Matrix.conjTranspose_apply] using this

lemma embed_psd (A : Matrix Bool Bool ℂ) (hA : A.PosSemidef) : (embedFirst (n := n) A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨embed_herm A hA.1, fun v => ?_⟩
  rw [quad_embed]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 _

/-- The diagonal projector onto configurations outside the block. -/
def Dm : Mat n := Matrix.diagonal fun z => if cnd z then (0 : ℂ) else 1

lemma Dm_psd : (Dm (n := n)).PosSemidef := by
  unfold Dm
  rw [Matrix.posSemidef_diagonal_iff]
  intro z; split_ifs <;> simp

lemma trace_embed_Dm (A : Matrix Bool Bool ℂ) : (embedFirst A * Dm (n := n)).trace = 0 := by
  rw [trace_embed_mul]
  simp [Dm, Matrix.diagonal_apply, xb_cnd]

lemma trace_Dm_embed (A : Matrix Bool Bool ℂ) : (Dm (n := n) * embedFirst A).trace = 0 := by
  rw [Matrix.trace_mul_comm, trace_embed_Dm]

lemma sum_not_cnd : ∑ z : Fin n → Bool, (if cnd z then (0 : ℂ) else 1) =
    (Fintype.card (Fin n → Bool) : ℂ) - 2 := by
  have h1 : ∑ z : Fin n → Bool, (if cnd z then (0 : ℂ) else 1) =
      ∑ z : Fin n → Bool, (1 : ℂ) - ∑ z : Fin n → Bool, (if cnd z then (1 : ℂ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  rw [h1, sum_cnd (fun _ => (1 : ℂ))]
  simp; norm_num

lemma trace_Dm : (Dm (n := n)).trace = (Fintype.card (Fin n → Bool) : ℂ) - 2 := by
  unfold Dm; rw [Matrix.trace_diagonal]; exact sum_not_cnd

lemma trace_Dm_Dm : (Dm (n := n) * Dm).trace = (Fintype.card (Fin n → Bool) : ℂ) - 2 := by
  unfold Dm
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, ← sum_not_cnd]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

end block

section twobytwo

/-- `|0⟩⟨0| + |+⟩⟨+| + |+i⟩⟨+i|`. -/
noncomputable def Mm : Matrix Bool Bool ℂ :=
  Matrix.of fun u v => if u then (if v then 1 else (1 + Complex.I) / 2)
    else (if v then (1 - Complex.I) / 2 else 2)

/-- The witness block `|+⟩⟨+| + |+i⟩⟨+i| + |0⟩⟨0| − 2·1`. -/
noncomputable def Wm : Matrix Bool Bool ℂ :=
  Matrix.of fun u v => if u then (if v then -1 else (1 + Complex.I) / 2)
    else (if v then (1 - Complex.I) / 2 else 0)

/-- The vector `(2, 1)`. -/
def phi : Bool → ℂ := fun u => if u then 1 else 2

/-- `|φ⟩⟨φ|`. -/
def Phim : Matrix Bool Bool ℂ := Matrix.vecMulVec phi (star phi)

lemma tr_M : Mm.trace = 3 := by
  simp [Mm, Matrix.trace, Fintype.sum_bool]; norm_num

lemma tr_MM : (Mm * Mm).trace = 6 := by
  simp [Mm, Matrix.trace, Matrix.mul_apply, Fintype.sum_bool]
  ring_nf; simp [Complex.I_sq]; ring_nf

lemma tr_WM : (Wm * Mm).trace = 0 := by
  simp [Wm, Mm, Matrix.trace, Matrix.mul_apply, Fintype.sum_bool]
  ring_nf
  try simp [Complex.I_sq]
  try ring_nf

lemma tr_WPhi : (Wm * Phim).trace = 1 := by
  simp [Wm, Phim, phi, Matrix.trace, Matrix.mul_apply, Fintype.sum_bool, Matrix.vecMulVec_apply,
    map_ofNat]
  try ring_nf

lemma tr_MPhi : (Mm * Phim).trace = 11 := by
  simp [Mm, Phim, phi, Matrix.trace, Matrix.mul_apply, Fintype.sum_bool, Matrix.vecMulVec_apply,
    map_ofNat]
  ring_nf

lemma tr_PhiPhi : (Phim * Phim).trace = 25 := by
  simp [Phim, phi, Matrix.trace, Matrix.mul_apply, Fintype.sum_bool, Matrix.vecMulVec_apply,
    map_ofNat]
  norm_num

lemma tr_Phi : Phim.trace = 5 := by
  simp [Phim, phi, Matrix.trace, Fintype.sum_bool, Matrix.vecMulVec_apply, map_ofNat]; norm_num

lemma Phi_psd : Phim.PosSemidef := Matrix.posSemidef_vecMulVec_self_star phi

lemma M_psd : Mm.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext u w
    cases u <;> cases w <;> simp [Mm, Matrix.conjTranspose_apply, Complex.ext_iff] <;> norm_num
  · simp only [dotProduct, Matrix.mulVec, Fintype.sum_bool, Pi.star_apply, Mm, Matrix.of_apply,
      if_true, if_false]
    rw [Complex.nonneg_iff]
    constructor
    · simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.add_im, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      nlinarith [sq_nonneg (2 * (v false).re + ((v true).re + (v true).im) / 2),
        sq_nonneg (2 * (v false).im + ((v true).im - (v true).re) / 2),
        sq_nonneg (v true).re, sq_nonneg (v true).im]
    · simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.add_im, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.zero_im]
      norm_num
      ring

end twobytwo

section witness

variable {n : ℕ} [NeZero n]

lemma witness_val (ψ : Ket n) :
    ovl (embedFirst Wm) (proj ψ) =
      ((1 - Complex.I) / 2 * ψ (xb true) * star (ψ (xb false)) +
        (1 + Complex.I) / 2 * ψ (xb false) * star (ψ (xb true)) -
        ψ (xb true) * star (ψ (xb true))).re := by
  unfold ovl
  rw [trace_embed_mul]
  simp only [proj, Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_bool, Wm, Matrix.of_apply,
    if_true, if_false, Bool.false_eq_true]
  congr 1
  ring

lemma witness_stab (ψ : Ket n) (hψ : IsStabilizerState ψ) : ovl (embedFirst Wm) (proj ψ) ≤ 0 := by
  rw [witness_val]
  set a := ψ (xb false) with ha
  set b := ψ (xb true) with hb
  by_cases hb0 : b = 0
  · rw [hb0]; simp
  by_cases ha0 : a = 0
  · rw [ha0]
    simp only [star_zero, mul_zero, zero_mul, zero_add, Complex.sub_re, Complex.zero_re, zero_sub,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re]
    nlinarith [sq_nonneg b.re, sq_nonneg b.im]
  obtain ⟨u, hu, hbu⟩ := amp_rel hψ (xb false) (xb true) ha0 hb0
  rw [← hb] at hbu
  rw [hbu]
  simp only [U4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;>
    nlinarith [sq_nonneg a.re, sq_nonneg a.im]

lemma witness_STAB (σ : Mat n) (hσ : σ ∈ (STAB : Set (Mat n))) : ovl (embedFirst Wm) σ ≤ 0 := by
  have hconv : Convex ℝ {τ : Mat n | ovl (embedFirst Wm) τ ≤ 0} := by
    intro τ1 h1 τ2 h2 c1 c2 hc1 hc2 _
    simp only [Set.mem_setOf_eq, ovl] at h1 h2 ⊢
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    nlinarith [mul_nonneg hc1 (neg_nonneg.mpr h1), mul_nonneg hc2 (neg_nonneg.mpr h2)]
  have hsub : {ρ : Mat n | ∃ ψ : (Fin n → Bool) → ℂ, IsStabilizerState ψ ∧
      ρ = Matrix.vecMulVec ψ (star ψ)} ⊆ {τ : Mat n | ovl (embedFirst Wm) τ ≤ 0} := by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact witness_stab ψ hψ
  exact convexHull_min hsub hconv hσ

lemma trace_embed (A : Matrix Bool Bool ℂ) : (embedFirst (n := n) A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, embed_apply]
  have : ∀ x : Fin n → Bool, (if cnd x then (if cnd x then A (x 0) (x 0) else 0) else 0) =
      if cnd x then A (x 0) (x 0) else 0 := by
    intro x; by_cases h : cnd x <;> simp [h]
  simp only [this]
  rw [sum_cnd (fun x => A (x 0) (x 0))]
  simp [xb_zero, Fintype.sum_bool, add_comm]

lemma card_conf_n : (Fintype.card (Fin n → Bool) : ℂ) = (2 : ℂ) ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; ring

end witness

section construction

variable {n : ℕ} [NeZero n]

/-- The boundary state (Eq. (C1)). -/
noncomputable def rho0 (c : ℝ) : Mat n :=
  embedFirst (((c / 2 : ℝ) : ℂ) • Mm) + ((c : ℝ) : ℂ) • Dm

/-- The pure state `|φ⟩⟨φ|/5 ⊗ |0^{n−1}⟩⟨0^{n−1}|` with positive witness value. -/
noncomputable def rho1 : Mat n := embedFirst (((1 / 5 : ℝ) : ℂ) • Phim)

lemma tr_rho0 (c : ℝ) : (rho0 (n := n) c).trace = ((c * (2 ^ n - 1 / 2) : ℝ) : ℂ) := by
  unfold rho0
  rw [Matrix.trace_add, trace_embed, Matrix.trace_smul, Matrix.trace_smul, tr_M, trace_Dm,
    card_conf_n]
  simp only [smul_eq_mul]; push_cast; ring

lemma tr_rho1 : (rho1 (n := n)).trace = 1 := by
  unfold rho1
  rw [trace_embed, Matrix.trace_smul, tr_Phi]
  simp only [smul_eq_mul]; push_cast; norm_num

lemma tr_00 (c : ℝ) : (rho0 (n := n) c * rho0 c).trace = ((c ^ 2 * (2 ^ n - 1 / 2) : ℝ) : ℂ) := by
  unfold rho0
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, trace_embed_embed, trace_embed_Dm, trace_Dm_embed, trace_Dm_Dm, card_conf_n,
    smul_eq_mul, tr_MM]
  push_cast; ring

lemma tr_01 (c : ℝ) : (rho0 (n := n) c * rho1).trace = ((11 * c / 10 : ℝ) : ℂ) := by
  unfold rho0 rho1
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, trace_embed_embed, trace_Dm_embed, smul_eq_mul, tr_MPhi]
  push_cast; ring

lemma tr_10 (c : ℝ) : (rho1 (n := n) * rho0 c).trace = ((11 * c / 10 : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm, tr_01]

lemma tr_11 : (rho1 (n := n) * rho1).trace = 1 := by
  unfold rho1
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, trace_embed_embed, smul_eq_mul,
    tr_PhiPhi]
  push_cast; norm_num

lemma wit_0 (c : ℝ) : (embedFirst Wm * rho0 (n := n) c).trace = 0 := by
  unfold rho0
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    trace_embed_embed, trace_embed_Dm, smul_eq_mul, tr_WM]
  simp

lemma wit_1 : (embedFirst Wm * rho1 (n := n)).trace = ((1 / 5 : ℝ) : ℂ) := by
  unfold rho1
  simp only [Matrix.mul_smul, Matrix.trace_smul, trace_embed_embed, smul_eq_mul, tr_WPhi, mul_one]

lemma rho0_psd (c : ℝ) (hc : 0 ≤ c) : (rho0 (n := n) c).PosSemidef := by
  unfold rho0
  refine Matrix.PosSemidef.add (embed_psd _ (M_psd.smul ?_)) (Dm_psd.smul ?_)
  · exact Complex.zero_le_real.mpr (by linarith)
  · exact Complex.zero_le_real.mpr hc

lemma rho1_psd : (rho1 (n := n)).PosSemidef := by
  unfold rho1
  exact embed_psd _ (Phi_psd.smul (Complex.zero_le_real.mpr (by norm_num)))

end construction

section stab

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The product eigenstate `⊗_q |e_{P_q, o_q}⟩`. -/
noncomputable def estate (P : Q → Fin 4) (o : Q → Bool) : (Q → Bool) → ℂ :=
  tensorVec (fun q => ev1 (P q) (o q))

/-- Site operators of the stabilizer element indexed by `T`. -/
noncomputable def siteOp (P : Q → Fin 4) (o : Q → Bool) (T : Finset Q) (q : Q) : Matrix Bool Bool ℂ :=
  if q ∈ T then sg (o q) • pauli1 (bb (P q)) else 1

/-- The stabilizer element indexed by `T ⊆ Q`. -/
noncomputable def gT (P : Q → Fin 4) (o : Q → Bool) (T : Finset Q) : Op Q :=
  tensorOp (siteOp P o T)

lemma site_sq (P : Q → Fin 4) (o : Q → Bool) (q : Q) :
    (sg (o q) • pauli1 (bb (P q))) * (sg (o q) • pauli1 (bb (P q))) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq1, sg_sq, one_smul]

lemma gT_mul (P : Q → Fin 4) (o : Q → Bool) (T1 T2 : Finset Q) :
    gT P o T1 * gT P o T2 = gT P o (symmDiff T1 T2) := by
  unfold gT
  rw [tensorOp_mul]
  congr 1
  funext q
  simp only [siteOp, Finset.mem_symmDiff]
  by_cases h1 : q ∈ T1 <;> by_cases h2 : q ∈ T2
  · simp only [h1, h2, if_true, not_true_eq_false, and_false, false_and, or_self, if_false]
    exact site_sq P o q
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

lemma gT_empty (P : Q → Fin 4) (o : Q → Bool) : gT P o ∅ = 1 := by
  unfold gT
  have : siteOp P o ∅ = fun _ => (1 : Matrix Bool Bool ℂ) := by
    funext q; simp [siteOp]
  rw [this, tensorOp_one]

lemma gT_fix (P : Q → Fin 4) (o : Q → Bool) (T : Finset Q) :
    gT P o T *ᵥ estate P o = estate P o := by
  unfold gT estate
  rw [tensorOp_mulVec]
  congr 1
  funext q
  simp only [siteOp]
  split_ifs
  · rw [Matrix.smul_mulVec, eig1, smul_smul, sg_sq, one_smul]
  · rw [Matrix.one_mulVec]

lemma estate_unit (P : Q → Fin 4) (o : Q → Bool) : ∑ x, ‖estate P o x‖ ^ 2 = 1 := by
  unfold estate
  rw [norm_tensorVec]
  exact Finset.prod_eq_one (fun q _ => unit1 _ _)

lemma estate_ne (P : Q → Fin 4) (o : Q → Bool) : estate P o ≠ 0 := by
  intro h
  have := estate_unit P o
  rw [h] at this
  simp at this

lemma gT_pauli (P : Q → Fin 4) (o : Q → Bool) (T : Finset Q) : gT P o T ∈ pauliGroup Q := by
  set c : Q → ℂ := fun q => if q ∈ T then sg (o q) else 1 with hc
  set w : Q → Fin 4 := fun q => if q ∈ T then bb (P q) else 0 with hw
  have hsite : siteOp P o T = fun q => c q • pauli1 (w q) := by
    funext q; simp only [siteOp, hc, hw]; split_ifs <;> simp [pauli1]
  have hg : gT P o T = (∏ q, c q) • pauliOp w := by
    unfold gT pauliOp; rw [hsite, tensorOp_smul]
  have hc1 : ∀ q, c q * c q = 1 := by
    intro q; simp only [hc]; split_ifs <;> simp [sg_sq]
  have hprod : (∏ q, c q) * (∏ q, c q) = 1 := by
    rw [← Finset.prod_mul_distrib]; simp [hc1]
  rcases mul_self_eq_one_iff.mp hprod with h | h
  · exact ⟨0, w, by rw [hg, h]; simp⟩
  · exact ⟨2, w, by rw [hg, h]; simp [pow_two, Complex.I_mul_I]⟩

lemma gT_trace (P : Q → Fin 4) (o : Q → Bool) (T : Finset Q) (hT : T.Nonempty) :
    (gT P o T).trace = 0 := by
  obtain ⟨q, hq⟩ := hT
  unfold gT
  rw [tensorOp_trace]
  refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
  simp only [siteOp, if_pos hq, Matrix.trace_smul, tr1, if_neg (bb_ne (P q)), smul_zero]

lemma gT_inj (P : Q → Fin 4) (o : Q → Bool) : Function.Injective (gT P o) := by
  intro T1 T2 h
  have h1 : gT P o (symmDiff T1 T2) = 1 := by
    rw [← gT_mul, ← h, gT_mul, symmDiff_self]
    exact gT_empty P o
  by_contra hne
  have hT : (symmDiff T1 T2).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact hne (symmDiff_eq_bot.mp he)
  have htr := gT_trace P o _ hT
  rw [h1, Matrix.trace_one] at htr
  have : (Fintype.card (Q → Bool) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Q → Bool)).ne'
  exact this htr

lemma estate_stab (P : Q → Fin 4) (o : Q → Bool) : IsStabilizerState (estate P o) := by
  refine ⟨estate_unit P o, Set.range (gT P o), ?_, ⟨∅, gT_empty P o⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨T, rfl⟩; exact gT_pauli P o T
  · rintro _ ⟨T1, rfl⟩ _ ⟨T2, rfl⟩; exact ⟨symmDiff T1 T2, (gT_mul P o T1 T2).symm⟩
  · rintro _ ⟨T1, rfl⟩ _ ⟨T2, rfl⟩
    show gT P o T1 * gT P o T2 = gT P o T2 * gT P o T1
    rw [gT_mul, gT_mul, symmDiff_comm]
  · rintro ⟨T, hT⟩
    have hfix := gT_fix P o T
    rw [hT, Matrix.neg_mulVec, Matrix.one_mulVec] at hfix
    apply estate_ne P o
    have h2 : (2 : ℂ) • estate P o = 0 := by
      rw [two_smul]; nth_rewrite 1 [← hfix]; rw [neg_add_cancel]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · rw [Set.ncard_range_of_injective (gT_inj P o), Nat.card_eq_fintype_card, Fintype.card_finset]
  · rintro _ ⟨T, rfl⟩; exact gT_fix P o T

/-- The eigenvalue of `pauliOp P` on `estate P o`. -/
def lamR (P : Q → Fin 4) (o : Q → Bool) : ℝ :=
  ∏ q, (if P q = 0 then 1 else (if o q then -1 else 1))

lemma lamR_pm (P : Q → Fin 4) (o : Q → Bool) : lamR P o = 1 ∨ lamR P o = -1 := by
  have h : lamR P o * lamR P o = 1 := by
    unfold lamR; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun q _ => ?_
    split_ifs <;> norm_num
  exact mul_self_eq_one_iff.mp h

lemma sum_proj (P : Q → Fin 4) : ∑ o, proj (estate P o) = 1 := by
  unfold estate
  simp only [proj_tensorVec]
  rw [sum_tensorOp (fun q b => proj (ev1 (P q) b))]
  have : (fun q => ∑ b, proj (ev1 (P q) b)) = fun _ => (1 : Matrix Bool Bool ℂ) := by
    funext q; exact compl1 _
  rw [this, tensorOp_one]

lemma sum_lam_proj (P : Q → Fin 4) :
    ∑ o, ((lamR P o : ℝ) : ℂ) • proj (estate P o) = pauliOp P := by
  unfold estate
  have h1 : ∀ o : Q → Bool, ((lamR P o : ℝ) : ℂ) • proj (tensorVec fun q => ev1 (P q) (o q)) =
      tensorOp (fun q => (if P q = 0 then (1 : ℂ) else sg (o q)) • proj (ev1 (P q) (o q))) := by
    intro o
    rw [tensorOp_smul, proj_tensorVec]
    congr 1
    unfold lamR
    push_cast
    refine Finset.prod_congr rfl fun q _ => ?_
    simp only [sg]; split_ifs <;> simp
  simp only [h1]
  rw [sum_tensorOp (fun q b => (if P q = 0 then (1 : ℂ) else sg b) • proj (ev1 (P q) b))]
  unfold pauliOp
  congr 1
  funext q
  by_cases hq : P q = 0
  · simp only [hq, if_true, one_smul]; rw [compl1]; simp [pauli1]
  · simp only [hq, if_false]; rw [spec1, bb_of_ne _ hq]

lemma sum_lam (P : Q → Fin 4) (hP : P ≠ 0) : ∑ o, lamR P o = 0 := by
  obtain ⟨q0, hq0⟩ : ∃ q, P q ≠ 0 := by
    by_contra h; push Not at h; exact hP (funext h)
  unfold lamR
  rw [← Fintype.prod_sum (fun (q : Q) (b : Bool) => if P q = 0 then (1 : ℝ) else if b then -1 else 1)]
  refine Finset.prod_eq_zero (Finset.mem_univ q0) ?_
  simp [hq0, Fintype.sum_bool]

lemma card_conf : (Fintype.card (Q → Bool) : ℝ) ≠ 0 := by
  exact_mod_cast (Fintype.card_pos (α := Q → Bool)).ne'

lemma proj_mem (P : Q → Fin 4) (o : Q → Bool) :
    proj (estate P o) ∈ (STAB : Set (Op Q)) :=
  subset_convexHull ℝ _ ⟨estate P o, estate_stab P o, rfl⟩

/-- `(I ± P)/d ∈ STAB` for a non-identity Pauli word. -/
lemma halfspace_mem (P : Q → Fin 4) (hP : P ≠ 0) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) :
    (((Fintype.card (Q → Bool) : ℝ)⁻¹ : ℝ) : ℂ) • (1 + (τ : ℂ) • pauliOp P) ∈ (STAB : Set (Op Q)) := by
  set d : ℝ := (Fintype.card (Q → Bool) : ℝ) with hd
  have hd0 : d ≠ 0 := card_conf
  have hdpos : 0 < d := by rw [hd]; exact_mod_cast Fintype.card_pos
  set w : (Q → Bool) → ℝ := fun o => (1 + τ * lamR P o) / d with hw
  have h2 : ∀ o, w o • proj (estate P o) = ((d⁻¹ : ℝ) : ℂ) • (proj (estate P o) +
      (τ : ℂ) • (((lamR P o : ℝ) : ℂ) • proj (estate P o))) := by
    intro o
    have e1 : proj (estate P o) + (τ : ℂ) • (((lamR P o : ℝ) : ℂ) • proj (estate P o)) =
        (1 + (τ : ℂ) * ((lamR P o : ℝ) : ℂ)) • proj (estate P o) := by
      rw [add_smul, one_smul, smul_smul]
    rw [e1, smul_smul, ← Complex.coe_smul]
    congr 1
    simp only [hw]
    push_cast
    field_simp
  have hrepr : ((d⁻¹ : ℝ) : ℂ) • (1 + (τ : ℂ) • pauliOp P) = ∑ o, w o • proj (estate P o) := by
    rw [Finset.sum_congr rfl fun o _ => h2 o, ← Finset.smul_sum, Finset.sum_add_distrib,
      ← Finset.smul_sum, sum_proj, sum_lam_proj]
  rw [hrepr]
  refine (convex_convexHull ℝ _).sum_mem (fun o _ => ?_) ?_ (fun o _ => proj_mem P o)
  · simp only [hw]
    apply div_nonneg _ hdpos.le
    rcases hτ with h | h <;> rcases lamR_pm P o with h' | h' <;> rw [h, h'] <;> norm_num
  · simp only [hw]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, sum_lam P hP]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    rw [hd]; exact div_self hd0

lemma mixed_mem : (((Fintype.card (Q → Bool) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Op Q) ∈ (STAB : Set (Op Q)) := by
  set d : ℝ := (Fintype.card (Q → Bool) : ℝ) with hd
  have hd0 : d ≠ 0 := card_conf
  have hdpos : 0 < d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have hrepr : ((d⁻¹ : ℝ) : ℂ) • (1 : Op Q) = ∑ o, (d⁻¹ : ℝ) • proj (estate (0 : Q → Fin 4) o) := by
    rw [← Finset.smul_sum, sum_proj, Complex.coe_smul]
  rw [hrepr]
  refine (convex_convexHull ℝ _).sum_mem (fun o _ => inv_nonneg.mpr hdpos.le) ?_
    (fun o _ => proj_mem 0 o)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hd]; exact mul_inv_cancel₀ hd0

end stab


section ec

variable {n : ℕ} [NeZero n]

lemma embed_smul (r : ℂ) (A : Matrix Bool Bool ℂ) :
    embedFirst (n := n) (r • A) = r • embedFirst A := by
  ext x y; simp only [embed_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma embed_add (A B : Matrix Bool Bool ℂ) :
    embedFirst (n := n) (A + B) = embedFirst A + embedFirst B := by
  ext x y; simp only [embed_apply, Matrix.add_apply]; split_ifs <;> simp

lemma embed_sub (A B : Matrix Bool Bool ℂ) :
    embedFirst (n := n) (A - B) = embedFirst A - embedFirst B := by
  ext x y; simp only [embed_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma Mm_eq : Mm = proj ket0 + proj ketPlus + proj ketPlusI := by
  ext u v
  cases u <;> cases v <;>
    simp [Mm, proj, ket0, ketPlus, ketPlusI, Matrix.vecMulVec_apply] <;>
    ring_nf <;> (try simp [← Complex.ofReal_pow, Real.sq_sqrt, ← Complex.ofReal_inv]) <;> ring_nf <;>
    (try simp [Complex.ext_iff]) <;> norm_num

lemma Wm_eq : Wm = Mm - (2 : ℂ) • 1 := by
  ext u v
  cases u <;> cases v <;> simp [Wm, Mm] <;> norm_num

lemma Dm_eq : (Dm (n := n)) = Matrix.diagonal (fun z : Fin n → Bool =>
    open Classical in if ∀ i : Fin n, i ≠ 0 → z i = false then (0 : ℂ) else 1) := by
  unfold Dm
  congr 1

lemma rhoStar_eq : rhoStar n = rho0 (1 / ((2 : ℝ) ^ n - 1 / 2)) := by
  unfold rhoStar rho0
  rw [Dm_eq, embed_smul, ← Mm_eq]
  congr 2
  try (push_cast; ring)

lemma rho0_alt (c : ℝ) : rho0 (n := n) c = ((c : ℝ) : ℂ) • (1 : Mat n) +
    (((c / 2 : ℝ)) : ℂ) • embedFirst Wm := by
  unfold rho0 Dm
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, embed_apply, Matrix.diagonal_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hx : cnd x <;> by_cases hy : cnd y
  · have hxy : (x = y) ↔ (x 0 = y 0) := by
      constructor
      · rintro rfl; rfl
      · intro h; rw [cnd_eq x hx, cnd_eq y hy, h]
    simp only [hx, hy, if_true, Wm_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases h : x = y
    · subst h; simp; push_cast; ring
    · have h' : x 0 ≠ y 0 := fun h' => h (hxy.mpr h')
      simp only [h, h', if_false]; push_cast; ring
  · have : x ≠ y := fun h => hy (h ▸ hx)
    simp [hx, hy, this]
  · have : x ≠ y := fun h => hx (h ▸ hy)
    simp [hx, hy, this]
  · by_cases h : x = y
    · simp [hx, hy, h]
    · simp [hx, hy, h]

/-- The Pauli word with letter `b` on qubit `0` and the identity elsewhere. -/
def Pb (b : Fin 4) : Fin n → Fin 4 := fun q => if q = 0 then b else 0

lemma estate_block (b : Fin 4) (x : Fin n → Bool) :
    estate (Pb b) (fun _ => false) x = if cnd x then ev1 b false (x 0) else 0 := by
  unfold estate tensorVec
  rw [Fintype.prod_eq_mul_prod_compl (0 : Fin n)]
  simp only [Pb, if_true]
  have hrest : ∏ q ∈ ({0}ᶜ : Finset (Fin n)), ev1 (if q = 0 then b else 0) false (x q) =
      if cnd x then 1 else 0 := by
    by_cases hx : cnd x
    · rw [if_pos hx]
      refine Finset.prod_eq_one fun q hq => ?_
      have hq0 : q ≠ 0 := by simpa using hq
      simp [hq0, ev1, hx q hq0]
    · rw [if_neg hx]
      unfold cnd at hx; push Not at hx
      obtain ⟨q, hq0, hxq⟩ := hx
      refine Finset.prod_eq_zero (by simpa using hq0) ?_
      simp [hq0, ev1, hxq]
  rw [hrest]
  split_ifs <;> simp

lemma proj_block (b : Fin 4) :
    proj (estate (Pb (n := n) b) (fun _ => false)) = embedFirst (proj (ev1 b false)) := by
  ext x y
  simp only [proj, Matrix.vecMulVec_apply, Pi.star_apply, estate_block, embed_apply]
  by_cases hx : cnd x <;> by_cases hy : cnd y <;> simp [hx, hy]

lemma ev1_ket0 : ev1 0 false = ket0 := by funext x; cases x <;> simp [ev1, ket0]
lemma ev1_plus : ev1 1 false = ketPlus := by funext x; cases x <;> simp [ev1, ketPlus, sq2]
lemma ev1_plusI : ev1 2 false = ketPlusI := by funext x; cases x <;> simp [ev1, ketPlusI, sq2]

lemma estate_basis (z x : Fin n → Bool) : estate (0 : Fin n → Fin 4) z x = if x = z then 1 else 0 := by
  unfold estate tensorVec
  by_cases h : x = z
  · subst h; simp [ev1]
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, x q ≠ z q := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [ev1, hq])

lemma sum_basis_proj (w : (Fin n → Bool) → ℂ) :
    ∑ z, w z • proj (estate (0 : Fin n → Fin 4) z) = Matrix.diagonal w := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, proj, Matrix.vecMulVec_apply, Pi.star_apply,
    estate_basis, smul_eq_mul, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz; simp [Ne.symm hz]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : x = z
    · subst hxz; simp [Ne.symm h]
    · simp [hxz]

lemma rho0_mem (c : ℝ) (hc : 0 ≤ c) (hcD : c * ((2 : ℝ) ^ n - 1 / 2) = 1) :
    rho0 (n := n) c ∈ (STAB : Set (Mat n)) := by
  set e : Fin 3 → Mat n := ![proj (estate (Pb 0) (fun _ => false)),
    proj (estate (Pb 1) (fun _ => false)), proj (estate (Pb 2) (fun _ => false))] with he
  set w : Fin 3 ⊕ (Fin n → Bool) → ℝ := fun i => i.elim (fun _ => c / 2)
    (fun z => if cnd z then 0 else c) with hw
  set pt : Fin 3 ⊕ (Fin n → Bool) → Mat n := fun i => i.elim e
    (fun z => proj (estate (0 : Fin n → Fin 4) z)) with hpt
  have hrepr : rho0 (n := n) c = ∑ i, w i • pt i := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three]
    simp only [hw, hpt, Sum.elim_inl, Sum.elim_inr, he, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [proj_block, proj_block, proj_block, ev1_ket0, ev1_plus, ev1_plusI]
    have hz : ∑ z : Fin n → Bool, (if cnd z then (0 : ℝ) else c) • proj (estate (0 : Fin n → Fin 4) z) =
        ((c : ℝ) : ℂ) • Dm := by
      have : ∀ z : Fin n → Bool, (if cnd z then (0 : ℝ) else c) • proj (estate (0 : Fin n → Fin 4) z) =
          (((if cnd z then (0 : ℂ) else 1)) * ((c : ℝ) : ℂ)) • proj (estate (0 : Fin n → Fin 4) z) := by
        intro z
        rw [← Complex.coe_smul]
        congr 1
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun z _ => this z, sum_basis_proj]
      unfold Dm
      ext x y
      simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hz]
    unfold rho0
    rw [Mm_eq, embed_smul, embed_add, embed_add]
    simp only [← Complex.coe_smul, smul_add]
    try abel
  rw [hrepr]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ (fun i _ => ?_)
  · rcases i with i | z
    · simp only [hw, Sum.elim_inl]; linarith
    · simp only [hw, Sum.elim_inr]; split_ifs <;> linarith
  · rw [Fintype.sum_sum_type]
    simp only [hw, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h2 : ∑ z : Fin n → Bool, (if cnd z then (0 : ℝ) else c) = c * ((2 : ℝ) ^ n - 2) := by
      have := sum_not_cnd (n := n)
      rw [card_conf_n] at this
      have h3 : ∑ z : Fin n → Bool, (if cnd z then (0 : ℝ) else c) =
          c * ∑ z : Fin n → Bool, (if cnd z then (0 : ℝ) else 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_; split_ifs <;> simp
      rw [h3]
      congr 1
      have h4 : ((∑ z : Fin n → Bool, (if cnd z then (0 : ℝ) else 1) : ℝ) : ℂ) = (2 : ℂ) ^ n - 2 := by
        push_cast
        rw [← this]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> simp
      exact_mod_cast h4
    rw [h2]; push_cast; linarith
  · rcases i with i | z
    · simp only [hpt, Sum.elim_inl, he]
      fin_cases i
      · exact proj_mem _ _
      · exact proj_mem _ _
      · exact proj_mem _ _
    · exact proj_mem _ _

/-- `3/4 · 1 + 1/2 · W₁`. -/
noncomputable def B2 : Matrix Bool Bool ℂ := (3 / 4 : ℂ) • 1 + (1 / 2 : ℂ) • Wm

lemma B2_psd : B2.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext u w
    cases u <;> cases w <;> simp [B2, Wm, Matrix.conjTranspose_apply, Complex.ext_iff] <;> norm_num
  · simp only [dotProduct, Matrix.mulVec, Fintype.sum_bool, Pi.star_apply, B2, Wm, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, if_true, if_false,
      Bool.false_eq_true, Bool.true_eq_false]
    rw [Complex.nonneg_iff]
    constructor
    · simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.add_im, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      nlinarith [sq_nonneg ((v false).re + ((v true).re + (v true).im) / 3),
        sq_nonneg ((v false).im + ((v true).im - (v true).re) / 3),
        sq_nonneg (v true).re, sq_nonneg (v true).im]
    · simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.add_im, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.zero_im]
      norm_num
      ring

lemma one_split : (1 : Mat n) = Dm + embedFirst 1 := by
  ext x y
  simp only [Matrix.add_apply, Dm, Matrix.diagonal_apply, embed_apply, Matrix.one_apply]
  by_cases hx : cnd x <;> by_cases hy : cnd y
  · by_cases h : x = y
    · subst h; simp [hx]
    · have h' : x 0 ≠ y 0 := fun h' => h (by rw [cnd_eq x hx, cnd_eq y hy, h'])
      simp [hx, hy, h, h']
  · have : x ≠ y := fun h => hy (h ▸ hx)
    simp [hx, hy, this]
  · have : x ≠ y := fun h => hx (h ▸ hy)
    simp [hx, hy, this]
  · by_cases h : x = y
    · subst h; simp [hx]
    · simp [hx, hy, h]

lemma rho0_posDef (c : ℝ) (hc : 0 < c) : (rho0 (n := n) c).PosDef := by
  have e : rho0 (n := n) c = (((c / 4 : ℝ)) : ℂ) • (1 : Mat n) +
      ((((3 * c / 4 : ℝ)) : ℂ) • Dm + ((c : ℝ) : ℂ) • embedFirst B2) := by
    rw [rho0_alt]
    have h1 : ((c : ℝ) : ℂ) • (1 : Mat n) = (((c / 4 : ℝ)) : ℂ) • (1 : Mat n) +
        (((3 * c / 4 : ℝ)) : ℂ) • (Dm + embedFirst 1) := by
      rw [← one_split, ← add_smul]; congr 1; push_cast; ring
    rw [h1]
    unfold B2
    rw [embed_add, embed_smul, embed_smul, smul_add, smul_add, smul_smul, smul_smul]
    have h2 : ((c : ℝ) : ℂ) * (3 / 4 : ℂ) = (((3 * c / 4 : ℝ)) : ℂ) := by push_cast; ring
    have h3 : ((c : ℝ) : ℂ) * (1 / 2 : ℂ) = (((c / 2 : ℝ)) : ℂ) := by push_cast; ring
    rw [h2, h3]
    abel
  rw [e]
  refine Matrix.PosDef.add_posSemidef ?_ (Matrix.PosSemidef.add ?_ ?_)
  · rw [show ((((c / 4 : ℝ)) : ℂ) • (1 : Mat n)) = Matrix.diagonal (fun _ => (((c / 4 : ℝ)) : ℂ)) by
      ext x y; simp [Matrix.diagonal_apply, Matrix.one_apply]]
    exact Matrix.PosDef.diagonal (fun _ => Complex.zero_lt_real.mpr (by linarith))
  · exact Dm_psd.smul (Complex.zero_le_real.mpr (by linarith))
  · exact (embed_psd _ B2_psd).smul (Complex.zero_le_real.mpr hc.le)

end ec

end EC13aux

open EC13aux in
/-- **Appendix C, Eqs. (C1)–(C3)** (arXiv:2512.16777v2, p. 12; strict positivity p. 4). -/
theorem solution (n : ℕ) [NeZero n] :
    TriangleMagic.rhoStar n =
        (((1 : ℝ) / ((2 : ℝ) ^ n - 1 / 2) : ℝ) : ℂ) • (1 : TriangleMagic.Mat n) +
          (((1 / 2 : ℝ) / ((2 : ℝ) ^ n - 1 / 2) : ℝ) : ℂ) •
            TriangleMagic.embedFirst (TriangleMagic.proj TriangleMagic.ket0 +
              TriangleMagic.proj TriangleMagic.ketPlus + TriangleMagic.proj TriangleMagic.ketPlusI -
              (2 : ℂ) • 1) ∧
      TriangleMagic.rhoStar n ∈ (STAB : Set (TriangleMagic.Mat n)) ∧
      TriangleMagic.purity (TriangleMagic.rhoStar n) = 1 / ((2 : ℝ) ^ n - 1 / 2) ∧
      (∀ σ ∈ (STAB : Set (TriangleMagic.Mat n)),
        TriangleMagic.ovl (TriangleMagic.rhoStar n) σ ≤ TriangleMagic.purity (TriangleMagic.rhoStar n)) ∧
      (∃ σ ∈ TriangleMagic.stabProj n,
        TriangleMagic.ovl (TriangleMagic.rhoStar n) σ = TriangleMagic.purity (TriangleMagic.rhoStar n)) ∧
      (TriangleMagic.rhoStar n).PosDef := by
  set D : ℝ := (2 : ℝ) ^ n with hD
  have hD2 : 2 ≤ D := by
    rw [hD]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
  set c : ℝ := 1 / (D - 1 / 2) with hc
  have hcpos : 0 < c := by rw [hc]; apply div_pos one_pos; linarith
  have hcD : c * (D - 1 / 2) = 1 := by
    rw [hc, one_div, inv_mul_cancel₀ (by linarith : D - 1 / 2 ≠ 0)]
  have hstar : TriangleMagic.rhoStar n = rho0 c := rhoStar_eq
  have hpur : TriangleMagic.purity (rho0 (n := n) c) = c := by
    unfold TriangleMagic.purity TriangleMagic.ovl
    rw [tr_00, Complex.ofReal_re, ← hD, sq, mul_assoc, hcD, mul_one]
  -- overlap formula
  have hovl : ∀ σ : TriangleMagic.Mat n, TriangleMagic.ovl (rho0 c) σ =
      c * σ.trace.re + c / 2 * TriangleMagic.ovl (TriangleMagic.embedFirst Wm) σ := by
    intro σ
    unfold TriangleMagic.ovl
    rw [rho0_alt, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, smul_eq_mul,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have htrproj : ∀ ψ : TriangleMagic.Ket n, QThermalClassical.Supplement.IsStabilizerState ψ →
      (TriangleMagic.proj ψ).trace.re = 1 := by
    intro ψ hψ
    unfold TriangleMagic.proj
    rw [Matrix.trace_vecMulVec]
    have h1 := hψ.1
    have : ψ ⬝ᵥ star ψ = ((∑ a, ‖ψ a‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply]; push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rw [this, h1]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstar, rho0_alt, Wm_eq, Mm_eq]
    congr 2
    all_goals (try (rw [hc]; push_cast; ring))
  · rw [hstar]; exact rho0_mem c hcpos.le hcD
  · rw [hstar, hpur]
  · intro σ hσ
    rw [hstar, hpur]
    have hconv : Convex ℝ {τ : TriangleMagic.Mat n | TriangleMagic.ovl (rho0 c) τ ≤ c} := by
      intro τ1 h1 τ2 h2 c1 c2 hc1 hc2 hc12
      simp only [Set.mem_setOf_eq, TriangleMagic.ovl] at h1 h2 ⊢
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      nlinarith [mul_le_mul_of_nonneg_left h1 hc1, mul_le_mul_of_nonneg_left h2 hc2]
    have hsub : {ρ : TriangleMagic.Mat n | ∃ ψ : (Fin n → Bool) → ℂ,
        QThermalClassical.Supplement.IsStabilizerState ψ ∧ ρ = Matrix.vecMulVec ψ (star ψ)} ⊆
        {τ : TriangleMagic.Mat n | TriangleMagic.ovl (rho0 c) τ ≤ c} := by
      rintro _ ⟨ψ, hψ, rfl⟩
      show TriangleMagic.ovl (rho0 c) (TriangleMagic.proj ψ) ≤ c
      rw [hovl, htrproj ψ hψ]
      have := witness_stab ψ hψ
      nlinarith
    exact convexHull_min hsub hconv hσ
  · refine ⟨TriangleMagic.proj (estate (0 : Fin n → Fin 4) (fun _ => false)),
      ⟨_, estate_stab _ _, rfl⟩, ?_⟩
    rw [hstar, hpur, hovl, htrproj _ (estate_stab _ _), witness_val]
    have h0 : estate (0 : Fin n → Fin 4) (fun _ => false) (xb false) = 1 := by
      rw [estate_basis, if_pos]; funext i; simp [xb]
    have h1 : estate (0 : Fin n → Fin 4) (fun _ => false) (xb true) = 0 := by
      rw [estate_basis, if_neg]; intro h; have := congrFun h 0; simp [xb] at this
    rw [h0, h1]
    simp
  · rw [hstar]; exact rho0_posDef c hcpos
