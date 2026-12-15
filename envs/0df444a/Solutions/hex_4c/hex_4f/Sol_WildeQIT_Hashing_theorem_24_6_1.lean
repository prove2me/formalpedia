-- Prove2me | solution 1 for WildeQIT.Hashing.theorem_24_6_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:53:52.124518+00:00
-- url     : https://prove2.me/submissions/4fc55e67-522d-44b3-bdae-51343f45d3a6

import Definitions.hex_16.hex_4d.Def_QAlgorithms_Defs_QECC
open QAlgorithms Stabilizer

theorem I_pow_add' (a b : ℕ) : (Complex.I)^((a+b)%4) = Complex.I^a * Complex.I^b := by
  have h4 : ∀ m : ℕ, Complex.I^(m%4) = Complex.I^m := by
    intro m
    conv_rhs => rw [← Nat.mod_add_div m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
  rw [h4, pow_add]

theorem phase_val_add (a b : ZMod 4) : (Complex.I)^((a+b).val) = Complex.I^a.val * Complex.I^b.val := by
  rw [ZMod.val_add]; exact I_pow_add' _ _

theorem pauli_mat_mul (p q : Pauli) (a c : Bool) :
    ∑ b : Bool, p.mat a b * q.mat b c = Complex.I ^ (Pauli.mul p q).1.val * (Pauli.mul p q).2.mat a c := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  cases p <;> cases q <;> cases a <;> cases c <;>
    simp [Pauli.mat, Pauli.mul, pauliX, pauliY, pauliZ, Fintype.sum_bool, Matrix.one_apply, h1, h3, pow_succ]

theorem toMatrix_mul {n : ℕ} (P Q : PauliString n) :
    (P.mul Q).toMatrix = P.toMatrix * Q.toMatrix := by
  ext y x
  simp only [PauliString.toMatrix, PauliString.mul, Matrix.of_apply, Matrix.mul_apply]
  have : ∀ z : Qubits n, (Complex.I ^ P.phase.val * ∏ q, (P.ops q).mat (y q) (z q)) *
      (Complex.I ^ Q.phase.val * ∏ q, (Q.ops q).mat (z q) (x q)) =
      (Complex.I ^ P.phase.val * Complex.I ^ Q.phase.val) *
        ∏ q, ((P.ops q).mat (y q) (z q) * (Q.ops q).mat (z q) (x q)) := by
    intro z; rw [Finset.prod_mul_distrib]; ring
  simp_rw [this]
  rw [← Finset.mul_sum]
  have h2 : ∑ z : Qubits n, ∏ q, ((P.ops q).mat (y q) (z q) * (Q.ops q).mat (z q) (x q)) =
      ∏ q, ∑ b : Bool, (P.ops q).mat (y q) b * (Q.ops q).mat b (x q) := by
    rw [Finset.prod_univ_sum]
    rfl
  rw [h2]
  simp_rw [pauli_mat_mul]
  rw [Finset.prod_mul_distrib]
  have h3 : ∀ s : Finset (Fin n), ∏ q ∈ s, Complex.I ^ (Pauli.mul (P.ops q) (Q.ops q)).1.val =
      Complex.I ^ (∑ q ∈ s, (Pauli.mul (P.ops q) (Q.ops q)).1).val := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, phase_val_add, ih]
  rw [h3, phase_val_add, phase_val_add]
  ring

theorem pauli_mat_herm (p : Pauli) (a b : Bool) : (starRingEnd ℂ) (p.mat b a) = p.mat a b := by
  cases p <;> cases a <;> cases b <;> simp [Pauli.mat, pauliX, pauliY, pauliZ]

theorem conj_I_pow (k : ZMod 4) : (starRingEnd ℂ) (Complex.I ^ k.val) = Complex.I ^ (-k).val := by
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have e0 : (-(0 : ZMod 4)).val = 0 := rfl
  have e1 : (-(1 : ZMod 4)).val = 3 := rfl
  have e2 : (-(2 : ZMod 4)).val = 2 := rfl
  have e3 : (-(3 : ZMod 4)).val = 1 := rfl
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
  rcases hk with rfl | rfl | rfl | rfl <;> simp [v1, v2, v3, e0, e1, e2, e3, pow_succ]

theorem toMatrix_conjTranspose {n : ℕ} (P : PauliString n) :
    Matrix.conjTranspose P.toMatrix = (⟨-P.phase, P.ops⟩ : PauliString n).toMatrix := by
  ext y z
  simp only [PauliString.toMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', map_prod]
  simp only [RCLike.star_def, map_mul, map_prod, conj_I_pow, pauli_mat_herm]

theorem toMatrix_one {n : ℕ} : (⟨0, fun _ => Pauli.I⟩ : PauliString n).toMatrix = 1 := by
  ext y z
  simp only [PauliString.toMatrix, Matrix.of_apply, Matrix.one_apply, Pauli.mat]
  simp [Matrix.one_apply, Finset.prod_ite_zero, funext_iff]
  
theorem toMatrix_phase {n : ℕ} (φ e : ZMod 4) (ops : Fin n → Pauli) :
    (⟨φ + e, ops⟩ : PauliString n).toMatrix = Complex.I ^ e.val • (⟨φ, ops⟩ : PauliString n).toMatrix := by
  ext y z
  simp only [PauliString.toMatrix, Matrix.of_apply, Matrix.smul_apply, phase_val_add, smul_eq_mul]
  ring

theorem pauli_mul_ops_comm (p q : Pauli) : (Pauli.mul p q).2 = (Pauli.mul q p).2 := by
  cases p <;> cases q <;> rfl

theorem pauli_mul_phase_comm (p q : Pauli) :
    (Pauli.mul p q).1 = (Pauli.mul q p).1 ∨ (Pauli.mul p q).1 = (Pauli.mul q p).1 + 2 := by
  cases p <;> cases q <;> decide

theorem phase_sum_comm {n : ℕ} (P Q : PauliString n) :
    ∃ e : ZMod 4, (e = 0 ∨ e = 2) ∧ ∑ q, (Pauli.mul (P.ops q) (Q.ops q)).1 =
      ∑ q, (Pauli.mul (Q.ops q) (P.ops q)).1 + e := by
  have : ∀ s : Finset (Fin n), ∃ e : ZMod 4, (e = 0 ∨ e = 2) ∧ ∑ q ∈ s, (Pauli.mul (P.ops q) (Q.ops q)).1 =
      ∑ q ∈ s, (Pauli.mul (Q.ops q) (P.ops q)).1 + e := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, Or.inl rfl, by simp⟩
    | insert a s ha ih =>
      obtain ⟨e, he, hs⟩ := ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hs]
      rcases pauli_mul_phase_comm (P.ops a) (Q.ops a) with h | h
      · refine ⟨e, he, ?_⟩; rw [h]; ring
      · refine ⟨e + 2, ?_, ?_⟩
        · rcases he with rfl | rfl
          · right; decide
          · left; decide
        · rw [h]; ring
  exact this _

theorem toMatrix_comm_sign {n : ℕ} (P Q : PauliString n) :
    P.toMatrix * Q.toMatrix = Q.toMatrix * P.toMatrix ∨
    P.toMatrix * Q.toMatrix = -(Q.toMatrix * P.toMatrix) := by
  rw [← toMatrix_mul, ← toMatrix_mul]
  obtain ⟨e, he, hs⟩ := phase_sum_comm P Q
  have hops : (P.mul Q).ops = (Q.mul P).ops := by
    funext q; simp only [PauliString.mul]; exact pauli_mul_ops_comm _ _
  have hph : (P.mul Q).phase = (Q.mul P).phase + e := by
    simp only [PauliString.mul]; rw [hs]; ring
  have : (P.mul Q) = ⟨(Q.mul P).phase + e, (Q.mul P).ops⟩ := by
    cases h : P.mul Q; simp_all
  rw [this, toMatrix_phase]
  rcases he with rfl | rfl
  · left; simp
  · right
    have h2 : (2 : ZMod 4).val = 2 := rfl
    simp [h2]

theorem mem_pauliGroup_str {n : ℕ} {U : Matrix.unitaryGroup (Qubits n) ℂ} (hU : U ∈ pauliGroup n) :
    ∃ P : PauliString n, (U : Matrix (Qubits n) (Qubits n) ℂ) = P.toMatrix := by
  unfold pauliGroup at hU
  induction hU using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨⟨0, fun _ => Pauli.I⟩, by rw [toMatrix_one]; rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx; obtain ⟨Q, hQ⟩ := hy
    exact ⟨P.mul Q, by rw [toMatrix_mul, ← hP, ← hQ]; rfl⟩
  | inv x _ hx =>
    obtain ⟨P, hP⟩ := hx
    refine ⟨⟨-P.phase, P.ops⟩, ?_⟩
    rw [← toMatrix_conjTranspose, ← hP]
    show ((star x : Matrix.unitaryGroup (Qubits n) ℂ) : Matrix (Qubits n) (Qubits n) ℂ) = _
    rfl

theorem pauliGroup_comm_sign {n : ℕ} {U V : Matrix.unitaryGroup (Qubits n) ℂ}
    (hU : U ∈ pauliGroup n) (hV : V ∈ pauliGroup n) :
    (U : Matrix (Qubits n) (Qubits n) ℂ) * V = V * U ∨
    (U : Matrix (Qubits n) (Qubits n) ℂ) * V = -(V * U) := by
  obtain ⟨P, hP⟩ := mem_pauliGroup_str hU
  obtain ⟨Q, hQ⟩ := mem_pauliGroup_str hV
  rw [hP, hQ]; exact toMatrix_comm_sign P Q

theorem pauliGroup_finite (n : ℕ) : (pauliGroup n : Set (Matrix.unitaryGroup (Qubits n) ℂ)).Finite := by
  haveI : Finite (PauliString n) := by
    have : Function.Surjective (fun x : ZMod 4 × (Fin n → Pauli) => (⟨x.1, x.2⟩ : PauliString n)) :=
      fun P => ⟨(P.phase, P.ops), rfl⟩
    exact Finite.of_surjective _ this
  have hfin : (Set.range (fun P : PauliString n => P.toMatrix)).Finite := Set.finite_range _
  refine Set.Finite.of_finite_image (f := fun U : Matrix.unitaryGroup (Qubits n) ℂ =>
    (U : Matrix (Qubits n) (Qubits n) ℂ)) (hfin.subset ?_) (fun a _ b _ h => Subtype.ext h)
  rintro _ ⟨U, hU, rfl⟩
  obtain ⟨P, hP⟩ := mem_pauliGroup_str hU
  exact ⟨P, hP.symm⟩

open scoped Matrix in
theorem phase_calc {ι : Type*} [Fintype ι] [DecidableEq ι] (Pm P D : Matrix ι ι ℂ) (c : ℂ)
    (hPP : Pm * Pm = Pm) (hPh : Pmᴴ = Pm) (hc : c * star c = 1) (h : P * Pm = c • Pm)
    (hD1 : Pm * D = D) (hD2 : D * Pm = D) : Pm * P * D * Pᴴ * Pm = D := by
  have h1 : Pm * P * D = c • D := by
    calc Pm * P * D = Pm * P * (Pm * D) := by rw [hD1]
      _ = Pm * (P * Pm) * D := by simp only [Matrix.mul_assoc]
      _ = c • D := by rw [h, Matrix.mul_smul, Matrix.smul_mul, hPP, hD1]
  have h2 : Pm * Pᴴ = star c • Pm := by
    have := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hPh] at this
    exact this
  calc Pm * P * D * Pᴴ * Pm = (c • D) * Pᴴ * Pm := by rw [h1]
    _ = c • (D * Pm * Pᴴ * Pm) := by rw [hD2, Matrix.smul_mul, Matrix.smul_mul]
    _ = c • (D * (Pm * Pᴴ) * Pm) := by simp only [Matrix.mul_assoc]
    _ = D := by
      rw [h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc D Pm Pm, hPP, hD2, smul_smul, hc, one_smul]

open scoped Matrix in
theorem isChannel_of_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] {J : Type*} [Fintype J]
    (K : J → Matrix ι ι ℂ) (hK : ∑ j, (K j)ᴴ * K j = 1) : IsChannel (krausApply K) := by
  classical
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J, fun i => K (e.symm i), ?_, ?_⟩
  · unfold IsKrausFamily; rw [← hK]; exact (Equiv.sum_comp e.symm (fun j => (K j)ᴴ * K j))
  · intro ρ; unfold krausApply; exact (Equiv.sum_comp e.symm (fun j => K j * ρ * (K j)ᴴ)).symm

open scoped Matrix in
theorem abstract_recovery {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Pm : Matrix ι ι ℂ) (hPP : Pm * Pm = Pm) (hPh : Pmᴴ = Pm)
    (𝓔 : Set (Matrix ι ι ℂ)) (hfin : 𝓔.Finite) (hU : ∀ E ∈ 𝓔, Eᴴ * E = 1)
    (hd : ∀ E1 ∈ 𝓔, ∀ E2 ∈ 𝓔, Pm * (E1ᴴ * E2) * Pm = 0 ∨
       ∃ c : ℂ, c * star c = 1 ∧ (E1ᴴ * E2) * Pm = c • Pm) :
    ∃ R : Superop ι ι, IsChannel R ∧ ∀ E ∈ 𝓔, ∀ D : Matrix ι ι ℂ, Pm * D = D → D * Pm = D →
      D ≠ 0 → R (E * D * Eᴴ) = D := by
  classical
  have hU' : ∀ E ∈ 𝓔, E * Eᴴ = 1 := fun E hE => mul_eq_one_comm.mp (hU E hE)
  set PJ : Matrix ι ι ℂ → Matrix ι ι ℂ := fun E => E * Pm * Eᴴ with hPJdef
  have hPJPJ : ∀ E ∈ 𝓔, PJ E * PJ E = PJ E := by
    intro E hE
    simp only [hPJdef]
    calc E * Pm * Eᴴ * (E * Pm * Eᴴ) = E * Pm * (Eᴴ * E) * Pm * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = E * Pm * Eᴴ := by rw [hU E hE, Matrix.mul_one, Matrix.mul_assoc E, hPP]
  have hPJh : ∀ E, (PJ E)ᴴ = PJ E := by
    intro E; simp only [hPJdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh,
      Matrix.mul_assoc]
  have hort : ∀ E1 ∈ 𝓔, ∀ E2 ∈ 𝓔, Pm * (E1ᴴ * E2) * Pm = 0 → PJ E1 * PJ E2 = 0 := by
    intro E1 _ E2 _ h
    simp only [hPJdef]
    calc E1 * Pm * E1ᴴ * (E2 * Pm * E2ᴴ) = E1 * (Pm * (E1ᴴ * E2) * Pm) * E2ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h]; simp
  have hph : ∀ E1 ∈ 𝓔, ∀ E2 ∈ 𝓔, ∀ c : ℂ, c * star c = 1 → (E1ᴴ * E2) * Pm = c • Pm →
      PJ E1 = PJ E2 := by
    intro E1 h1 E2 h2 c hc h
    simp only [hPJdef]
    have hP : (E1ᴴ * E2) * Pm * (E1ᴴ * E2)ᴴ = Pm := by
      have h' : ((E1ᴴ * E2) * Pm) * ((E1ᴴ * E2) * Pm)ᴴ = (E1ᴴ * E2) * Pm * (E1ᴴ * E2)ᴴ := by
        rw [Matrix.conjTranspose_mul (E1ᴴ * E2) Pm, hPh]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Pm Pm, hPP]
      rw [← h', h, Matrix.conjTranspose_smul, hPh, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPP, hc,
        one_smul]
    have : E2 = E1 * (E1ᴴ * E2) := by rw [← Matrix.mul_assoc, hU' E1 h1, Matrix.one_mul]
    calc E1 * Pm * E1ᴴ = E1 * ((E1ᴴ * E2) * Pm * (E1ᴴ * E2)ᴴ) * E1ᴴ := by rw [hP]
      _ = E2 * Pm * E2ᴴ := by
          conv_rhs => rw [this]
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hmemPP : ∀ M ∈ (hfin.toFinset.image PJ), ∃ E ∈ 𝓔, PJ E = M := by
    intro M hM; rw [Finset.mem_image] at hM
    obtain ⟨E, hE, rfl⟩ := hM; exact ⟨E, hfin.mem_toFinset.mp hE, rfl⟩
  have hmemPP' : ∀ E ∈ 𝓔, PJ E ∈ (hfin.toFinset.image PJ) := fun E hE =>
    Finset.mem_image.mpr ⟨E, hfin.mem_toFinset.mpr hE, rfl⟩
  generalize hgen : hfin.toFinset.image PJ = PP at hmemPP hmemPP'
  classical
  let rep : Matrix ι ι ℂ → Matrix ι ι ℂ := fun M => if h : ∃ E ∈ 𝓔, PJ E = M then h.choose else 0
  have hrep : ∀ M ∈ PP, rep M ∈ 𝓔 ∧ PJ (rep M) = M := by
    intro M hM
    have h := hmemPP M hM
    simp only [rep, dif_pos h]; exact h.choose_spec
  have hdiff : ∀ E1 ∈ 𝓔, ∀ E2 ∈ 𝓔, PJ E1 ≠ PJ E2 → PJ E1 * PJ E2 = 0 := by
    intro E1 h1 E2 h2 hne
    rcases hd E1 h1 E2 h2 with h | ⟨c, hc, h⟩
    · exact hort E1 h1 E2 h2 h
    · exact absurd (hph E1 h1 E2 h2 c hc h) hne
  have hdiffM : ∀ M ∈ PP, ∀ M' ∈ PP, M ≠ M' → M * M' = 0 := by
    intro M hM M' hM' hne
    obtain ⟨E1, h1, rfl⟩ := hmemPP M hM
    obtain ⟨E2, h2, rfl⟩ := hmemPP M' hM'
    exact hdiff E1 h1 E2 h2 hne
  have hidM : ∀ M ∈ PP, M * M = M := by
    intro M hM; obtain ⟨E, h, rfl⟩ := hmemPP M hM; exact hPJPJ E h
  have hhM : ∀ M ∈ PP, Mᴴ = M := by
    intro M hM; obtain ⟨E, h, rfl⟩ := hmemPP M hM; exact hPJh E
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ M ∈ PP, M := ⟨_, rfl⟩
  have hQM : ∀ M ∈ PP, Q * M = M := by
    intro M hM
    rw [hQ, Finset.sum_mul, Finset.sum_eq_single M]
    · exact hidM M hM
    · intro M' hM' hne; exact hdiffM M' hM' M hM hne
    · intro h; exact absurd hM h
  have hQh : Qᴴ = Q := by
    rw [hQ, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun M hM => hhM M hM
  have hMQ : ∀ M ∈ PP, M * Q = M := by
    intro M hM
    have := congrArg Matrix.conjTranspose (hQM M hM)
    rw [Matrix.conjTranspose_mul, hQh, hhM M hM] at this
    exact this
  have hQQ : Q * Q = Q := by
    have h1 : Q * Q = ∑ M ∈ PP, M * Q := by rw [← Finset.sum_mul, ← hQ]
    rw [h1, Finset.sum_congr rfl fun M hM => hMQ M hM, ← hQ]
  have hKr : ∑ M ∈ PP, M = Q := hQ.symm
  let K : Option PP → Matrix ι ι ℂ := fun o => o.elim (1 - Q) (fun M => Pm * (rep M.1)ᴴ)
  have hKsome : ∀ M : PP, (K (some M))ᴴ * K (some M) = M.1 := by
    intro M
    obtain ⟨hr1, hr2⟩ := hrep M.1 M.2
    show (Pm * (rep M.1)ᴴ)ᴴ * (Pm * (rep M.1)ᴴ) = M.1
    generalize rep M.1 = E' at hr1 hr2
    rw [← hr2]
    simp only [hPJdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh]
    calc E' * Pm * (Pm * E'ᴴ) = E' * (Pm * Pm) * E'ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPP, Matrix.mul_assoc]
  have hKsum : ∑ o, (K o)ᴴ * K o = 1 := by
    rw [Fintype.sum_option]
    simp only [hKsome]
    rw [Finset.sum_coe_sort PP (fun M => M), hKr]
    show (1 - Q)ᴴ * (1 - Q) + Q = 1
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh, sub_mul, mul_sub, mul_sub, hQQ]
    simp
  refine ⟨krausApply K, isChannel_of_fintype K hKsum, ?_⟩
  intro E hE D hD1 hD2 hD0
  have hM0 : PJ E ∈ PP := hmemPP' E hE
  set ρ := E * D * Eᴴ with hρ
  have hρ1 : PJ E * ρ = ρ := by
    simp only [hPJdef, hρ]
    calc E * Pm * Eᴴ * (E * D * Eᴴ) = E * (Pm * (Eᴴ * E)) * D * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = E * D * Eᴴ := by rw [hU E hE, Matrix.mul_one, Matrix.mul_assoc E Pm D, hD1]
  have hρ2 : ρ * PJ E = ρ := by
    simp only [hPJdef, hρ]
    calc E * D * Eᴴ * (E * Pm * Eᴴ) = E * (D * (Eᴴ * E) * Pm) * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = E * D * Eᴴ := by rw [hU E hE, Matrix.mul_one, hD2, Matrix.mul_assoc]
  unfold krausApply
  rw [Fintype.sum_option]
  have hnone : K none * ρ * (K none)ᴴ = 0 := by
    show (1 - Q) * ρ * (1 - Q)ᴴ = 0
    have : (1 - Q) * ρ = 0 := by
      rw [← hρ1, ← Matrix.mul_assoc, sub_mul, one_mul, hQM _ hM0, sub_self, Matrix.zero_mul]
    rw [this, Matrix.zero_mul]
  rw [hnone, zero_add]
  rw [Finset.sum_eq_single (⟨PJ E, hM0⟩ : PP)]
  · -- the main term
    obtain ⟨hr1, hr2⟩ := hrep (PJ E) hM0
    set E' := rep (PJ E) with hE'
    show (Pm * E'ᴴ) * ρ * (Pm * E'ᴴ)ᴴ = D
    rcases hd E' hr1 E hE with h | ⟨c, hc, h⟩
    · exfalso
      have h0 := hort E' hr1 E hE h
      rw [hr2, hPJPJ E hE] at h0
      have hPm0 : Pm = 0 := by
        have : Eᴴ * PJ E * E = Pm := by
          simp only [hPJdef]
          calc Eᴴ * (E * Pm * Eᴴ) * E = (Eᴴ * E) * Pm * (Eᴴ * E) := by simp only [Matrix.mul_assoc]
            _ = Pm := by rw [hU E hE]; simp
        rw [← this, h0]; simp
      exact hD0 (by rw [← hD1, hPm0, Matrix.zero_mul])
    · have hcalc := phase_calc Pm (E'ᴴ * E) D c hPP hPh hc h hD1 hD2
      rw [← hcalc]
      simp only [hρ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh,
        Matrix.mul_assoc]
  · intro M _ hne
    obtain ⟨hr1, hr2⟩ := hrep M.1 M.2
    have hne' : M.1 ≠ PJ E := fun h => hne (Subtype.ext h)
    have hMM : M.1 * PJ E = 0 := hdiffM M.1 M.2 (PJ E) hM0 hne'
    show (Pm * (rep M.1)ᴴ) * ρ * (Pm * (rep M.1)ᴴ)ᴴ = 0
    have hPmE : Pm * (rep M.1)ᴴ * M.1 = Pm * (rep M.1)ᴴ := by
      generalize rep M.1 = E' at hr1 hr2
      rw [← hr2]
      simp only [hPJdef]
      calc Pm * E'ᴴ * (E' * Pm * E'ᴴ) = Pm * (E'ᴴ * E') * Pm * E'ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU _ hr1, Matrix.mul_one, hPP]
    have : Pm * (rep M.1)ᴴ * ρ = 0 := by
      rw [← hPmE, ← hρ1, Matrix.mul_assoc _ M.1, ← Matrix.mul_assoc M.1, hMM]; simp
    rw [this, Matrix.zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

open scoped Matrix

theorem act_apply' {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act A v = Matrix.toEuclideanLin A v := by
  rw [Matrix.toEuclideanLin_apply]; rfl

theorem act_mul' {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A * B) v = act A (act B v) := by
  simp [act, Matrix.mulVec_mulVec]

theorem matrix_ext_act {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (h : ∀ v, act A v = act B v) : A = B := by
  ext a b
  have := congrArg (fun w : EuclideanSpace ℂ ι => w a) (h (EuclideanSpace.single b 1))
  simpa [act, Matrix.mulVec, dotProduct, EuclideanSpace.single_apply] using this

theorem act_adjoint' {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (v w : EuclideanSpace ℂ ι) :
    inner ℂ (act A v) w = inner ℂ v (act Aᴴ w) := by
  rw [act_apply', act_apply', Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

noncomputable def projMat {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Submodule ℂ (EuclideanSpace ℂ ι)) :
    Matrix ι ι ℂ :=
  Matrix.toEuclideanLin.symm
    ((T.starProjection : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι))

theorem act_projMat {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Submodule ℂ (EuclideanSpace ℂ ι))
    (v : EuclideanSpace ℂ ι) : act (projMat T) v = T.starProjection v := by
  rw [act_apply', projMat, LinearEquiv.apply_symm_apply]; rfl

theorem projMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Submodule ℂ (EuclideanSpace ℂ ι)) :
    projMat T * projMat T = projMat T := by
  apply matrix_ext_act; intro v
  rw [act_mul', act_projMat, act_projMat]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem T v)

theorem projMat_herm {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Submodule ℂ (EuclideanSpace ℂ ι)) :
    (projMat T)ᴴ = projMat T := by
  apply matrix_ext_act; intro v
  rw [act_apply', act_apply', Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have h1 : Matrix.toEuclideanLin (projMat T) = (T.starProjection : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) := by
    rw [projMat, LinearEquiv.apply_symm_apply]
  rw [h1, (Submodule.starProjection_isSymmetric T).adjoint_eq]

theorem act_of_mem_stab {n : ℕ} {S : Subgroup (Matrix.unitaryGroup (Qubits n) ℂ)}
    {ψ : EuclideanSpace ℂ (Qubits n)} (hψ : ψ ∈ stabilizedSpace S)
    {M : Matrix.unitaryGroup (Qubits n) ℂ} (hM : M ∈ S) :
    act (M : Matrix (Qubits n) (Qubits n) ℂ) ψ = ψ := by
  unfold stabilizedSpace at hψ
  rw [Submodule.mem_iInf] at hψ
  have h1 := hψ M
  rw [Submodule.mem_iInf] at h1
  have h2 := h1 hM
  rw [LinearMap.mem_ker, Matrix.toEuclideanLin_apply] at h2
  have h3 := congrArg WithLp.ofLp h2
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, WithLp.ofLp_zero] at h3
  have h4 : (M : Matrix (Qubits n) (Qubits n) ℂ).mulVec (WithLp.ofLp ψ) = WithLp.ofLp ψ := sub_eq_zero.mp h3
  unfold act
  rw [h4]

theorem stab_mul_proj {n : ℕ} {S : Subgroup (Matrix.unitaryGroup (Qubits n) ℂ)}
    {M : Matrix.unitaryGroup (Qubits n) ℂ} (hM : M ∈ S) :
    (M : Matrix (Qubits n) (Qubits n) ℂ) * projMat (stabilizedSpace S) = projMat (stabilizedSpace S) := by
  apply matrix_ext_act; intro v
  rw [act_mul', act_projMat]
  exact act_of_mem_stab (Submodule.starProjection_apply_mem _ v) hM

theorem proj_mul_stab {n : ℕ} {S : Subgroup (Matrix.unitaryGroup (Qubits n) ℂ)}
    {M : Matrix.unitaryGroup (Qubits n) ℂ} (hM : M ∈ S) :
    projMat (stabilizedSpace S) * (M : Matrix (Qubits n) (Qubits n) ℂ) = projMat (stabilizedSpace S) := by
  have h := stab_mul_proj (S := S) (S.inv_mem hM)
  have h' : ((M⁻¹ : Matrix.unitaryGroup (Qubits n) ℂ) : Matrix (Qubits n) (Qubits n) ℂ) =
      (M : Matrix (Qubits n) (Qubits n) ℂ)ᴴ := rfl
  rw [h'] at h
  have := congrArg Matrix.conjTranspose h
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, projMat_herm] at this

theorem I_pow_unit (m : ℕ) : Complex.I ^ m * star (Complex.I ^ m) = 1 := by
  rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]; simp

theorem dichotomy {n : ℕ} (S : Subgroup (Matrix.unitaryGroup (Qubits n) ℂ))
    (hSP : S ≤ pauliGroup n) (E : Set (Matrix.unitaryGroup (Qubits n) ℂ))
    (hE : E ⊆ (pauliGroup n : Set _))
    (hcond : ∀ E₁ ∈ E, ∀ E₂ ∈ E,
      star E₁ * E₂ ∉ (Subgroup.normalizer (S : Set (Matrix.unitaryGroup (Qubits n) ℂ)) : Set _)
        \ phaseMultiples S)
    (E1 E2 : Matrix.unitaryGroup (Qubits n) ℂ) (h1 : E1 ∈ E) (h2 : E2 ∈ E) :
    projMat (stabilizedSpace S) * ((E1 : Matrix (Qubits n) (Qubits n) ℂ)ᴴ * E2) * projMat (stabilizedSpace S) = 0 ∨
    ∃ c : ℂ, c * star c = 1 ∧ ((E1 : Matrix (Qubits n) (Qubits n) ℂ)ᴴ * E2) * projMat (stabilizedSpace S) =
      c • projMat (stabilizedSpace S) := by
  have hPc : ((star E1 * E2 : Matrix.unitaryGroup (Qubits n) ℂ) : Matrix (Qubits n) (Qubits n) ℂ) =
      (E1 : Matrix (Qubits n) (Qubits n) ℂ)ᴴ * E2 := rfl
  have hP : star E1 * E2 ∈ pauliGroup n := by
    have : star E1 = E1⁻¹ := rfl
    rw [this]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hE h1)) (hE h2)
  have hc := hcond E1 h1 E2 h2
  generalize star E1 * E2 = P at hP hPc hc
  rw [← hPc]
  by_cases hcomm : ∀ s ∈ S, (P : Matrix (Qubits n) (Qubits n) ℂ) * s = s * P
  · right
    have hcomm' : ∀ s ∈ S, P * s = s * P := fun s hs => Subtype.ext (hcomm s hs)
    have hN : P ∈ (Subgroup.normalizer (S : Set (Matrix.unitaryGroup (Qubits n) ℂ)) : Set _) := by
      show P ∈ Subgroup.normalizer (S : Set (Matrix.unitaryGroup (Qubits n) ℂ))
      rw [Subgroup.mem_normalizer_iff]
      intro h
      constructor
      · intro hh
        have : P * h * P⁻¹ = h := by rw [hcomm' h hh]; group
        rw [this]; exact hh
      · intro hh
        have hc2 := hcomm' _ hh
        have : P * (P * h * P⁻¹) = P * h := by
          calc P * (P * h * P⁻¹) = (P * h * P⁻¹) * P := hc2
            _ = P * h := by group
        have := mul_left_cancel this
        rw [this] at hh; exact hh
    have hph : P ∈ phaseMultiples S := by
      by_contra h
      exact hc ⟨hN, h⟩
    obtain ⟨c, M, hM, hPM⟩ := hph
    refine ⟨Complex.I ^ c.val, I_pow_unit _, ?_⟩
    rw [hPM, Matrix.smul_mul, stab_mul_proj hM]
  · left
    push_neg at hcomm
    obtain ⟨s, hs, hne⟩ := hcomm
    have hanti : (P : Matrix (Qubits n) (Qubits n) ℂ) * s = -(s * P) := by
      rcases pauliGroup_comm_sign hP (hSP hs) with h | h
      · exact absurd h hne
      · exact h
    have hPm1 : (s : Matrix (Qubits n) (Qubits n) ℂ) * projMat (stabilizedSpace S) = projMat (stabilizedSpace S) :=
      stab_mul_proj hs
    have hPm2 : projMat (stabilizedSpace S) * (s : Matrix (Qubits n) (Qubits n) ℂ) = projMat (stabilizedSpace S) :=
      proj_mul_stab hs
    set Pm := projMat (stabilizedSpace S)
    set X := Pm * (P : Matrix (Qubits n) (Qubits n) ℂ) * Pm with hX
    have hXneg : X = -X := by
      calc X = Pm * (P : Matrix (Qubits n) (Qubits n) ℂ) * (s * Pm) := by rw [hPm1]
        _ = Pm * ((P : Matrix (Qubits n) (Qubits n) ℂ) * s) * Pm := by simp only [Matrix.mul_assoc]
        _ = -(Pm * (s * (P : Matrix (Qubits n) (Qubits n) ℂ)) * Pm) := by
            rw [hanti]; simp [Matrix.mul_neg, Matrix.neg_mul]
        _ = -((Pm * s) * (P : Matrix (Qubits n) (Qubits n) ℂ) * Pm) := by simp only [Matrix.mul_assoc]
        _ = -X := by rw [hPm2]
    have h2X : (2 : ℂ) • X = 0 := by
      rw [two_smul]; nth_rewrite 1 [hXneg]; simp
    rcases smul_eq_zero.mp h2X with h | h
    · norm_num at h
    · exact h

theorem pureDensity_act {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    pureDensity (act A ψ) = A * pureDensity ψ * Aᴴ := by
  ext a b
  simp only [pureDensity, act, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, Finset.sum_mul, Finset.mul_sum, map_sum, map_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [RCLike.star_def]
  ring

theorem pureDensity_fixed {ι : Type*} [Fintype ι] [DecidableEq ι] (Pm : Matrix ι ι ℂ) (hPh : Pmᴴ = Pm)
    (ψ : EuclideanSpace ℂ ι) (h : act Pm ψ = ψ) :
    Pm * pureDensity ψ = pureDensity ψ ∧ pureDensity ψ * Pm = pureDensity ψ := by
  have hm : ∀ a, ∑ x, Pm a x * ψ x = ψ a := by
    intro a
    have := congrFun (congrArg WithLp.ofLp h) a
    simpa [act, Matrix.mulVec, dotProduct] using this
  have hherm : ∀ x b, (starRingEnd ℂ) (Pm b x) = Pm x b := by
    intro x b
    have := congrFun (congrFun hPh x) b
    simpa [Matrix.conjTranspose_apply] using this
  constructor
  · ext a b
    simp only [pureDensity, Matrix.mul_apply, Matrix.of_apply]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, hm]
  · ext a b
    simp only [pureDensity, Matrix.mul_apply, Matrix.of_apply]
    have h2 : ∑ x, (starRingEnd ℂ) (ψ x) * Pm x b = (starRingEnd ℂ) (ψ b) := by
      rw [← hm b, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, hherm x b]; ring
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, h2]

theorem pureDensity_ne_zero {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) (h : ‖ψ‖ = 1) :
    pureDensity ψ ≠ 0 := by
  intro h0
  have : ψ = 0 := by
    ext a
    have := congrFun (congrFun h0 a) a
    simp only [pureDensity, Matrix.of_apply, Matrix.zero_apply] at this
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · simpa using h
  rw [this] at h; simp at h

theorem norm_act_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℂ) (hE : Eᴴ * E = 1)
    (ψ : EuclideanSpace ℂ ι) : ‖act E ψ‖ = ‖ψ‖ := by
  have h : inner ℂ (act E ψ) (act E ψ) = inner ℂ ψ ψ := by
    rw [act_adjoint', ← act_mul', hE]
    congr 1
    ext a; simp [act]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖act E ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by exact_mod_cast h
  have := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
  exact this

theorem solution {n : ℕ} (S : Subgroup (Matrix.unitaryGroup (Qubits n) ℂ))
    (hSP : S ≤ pauliGroup n) (hSab : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a)
    (E : Set (Matrix.unitaryGroup (Qubits n) ℂ)) (hE : E ⊆ (pauliGroup n : Set _))
    (hcond : ∀ E₁ ∈ E, ∀ E₂ ∈ E,
      star E₁ * E₂ ∉ (Subgroup.normalizer (S : Set (Matrix.unitaryGroup (Qubits n) ℂ)) : Set _)
        \ phaseMultiples S) :
    Corrects (stabilizedSpace S) (Subtype.val '' E) := by
  classical
  have hfinE : (Subtype.val '' E).Finite := ((pauliGroup_finite n).subset hE).image _
  have hU : ∀ M ∈ (Subtype.val '' E : Set (Matrix (Qubits n) (Qubits n) ℂ)), Mᴴ * M = 1 := by
    rintro _ ⟨U, _, rfl⟩; exact U.2.1
  have hd : ∀ E1 ∈ (Subtype.val '' E : Set (Matrix (Qubits n) (Qubits n) ℂ)), ∀ E2 ∈ (Subtype.val '' E : Set (Matrix (Qubits n) (Qubits n) ℂ)),
      projMat (stabilizedSpace S) * (E1ᴴ * E2) * projMat (stabilizedSpace S) = 0 ∨
      ∃ c : ℂ, c * star c = 1 ∧ (E1ᴴ * E2) * projMat (stabilizedSpace S) = c • projMat (stabilizedSpace S) := by
    rintro _ ⟨U1, h1, rfl⟩ _ ⟨U2, h2, rfl⟩
    exact dichotomy S hSP E hE hcond U1 U2 h1 h2
  obtain ⟨R, hR, hRE⟩ := abstract_recovery (projMat (stabilizedSpace S)) (projMat_mul _) (projMat_herm _)
    _ hfinE hU hd
  refine ⟨R, hR, ?_⟩
  rintro _ ⟨U, hU1, rfl⟩ ψ hψ hψ1
  have hact : act (projMat (stabilizedSpace S)) ψ = ψ := by
    rw [act_projMat]; exact Submodule.starProjection_eq_self_iff.mpr hψ
  obtain ⟨hD1, hD2⟩ := pureDensity_fixed _ (projMat_herm _) ψ hact
  have key := hRE U.val ⟨U, hU1, rfl⟩ (pureDensity ψ) hD1 hD2 (pureDensity_ne_zero ψ hψ1)
  rw [pureDensity_act, key, norm_act_unitary _ (hU _ ⟨U, hU1, rfl⟩) ψ, hψ1]
  simp
