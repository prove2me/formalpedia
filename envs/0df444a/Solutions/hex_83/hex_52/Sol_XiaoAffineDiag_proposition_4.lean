-- Prove2me | solution 1 for XiaoAffineDiag.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:18:55.615078+00:00
-- url     : https://prove2.me/submissions/44ee32d8-cd1c-46c4-be47-881ca8ebfb84

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_25.hex_c8.Def_XiaoAffineDiag_cliffordLevel
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup

open Matrix

open XiaoAffineDiag

namespace P2M_835225b9

variable {n : ℕ}

/-- monomial matrix: entry `c v` at `(π v, v)` -/
def mono (π : Bits n → Bits n) (c : Bits n → ℂ) : Op n :=
  fun u v => if u = π v then c v else 0

theorem mono_mul (π σ : Bits n → Bits n) (c d : Bits n → ℂ) :
    mono π c * mono σ d = mono (π ∘ σ) (fun v => c (σ v) * d v) := by
  ext u v
  simp only [mul_apply, mono, Function.comp]
  rw [Finset.sum_eq_single (σ v)]
  · by_cases h : u = π (σ v) <;> simp [h]
  · intro b _ hb
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mono_congr {π π' : Bits n → Bits n} {c c' : Bits n → ℂ} (h1 : ∀ v, π v = π' v)
    (h2 : ∀ v, c v = c' v) : mono π c = mono π' c' := by
  have : π = π' := funext h1
  have : c = c' := funext h2
  subst_vars; rfl

theorem smul_mono (a : ℂ) (π : Bits n → Bits n) (c : Bits n → ℂ) :
    a • mono π c = mono π (fun v => a * c v) := by
  ext u v
  simp only [Matrix.smul_apply, mono, smul_eq_mul]
  split_ifs <;> simp

theorem one_eq : (1 : Op n) = mono id (fun _ => 1) := by
  ext u v
  simp only [Matrix.one_apply, mono, id]

theorem xMat_eq (x : Bits n) : xMat x = mono (· + x) (fun _ => 1) := rfl

theorem zMat_eq (z : Bits n) : zMat z = mono id (fun v => signOf (z ⬝ᵥ v)) := by
  ext u v
  simp only [zMat, mono, Matrix.diagonal_apply, id]
  split_ifs with h <;> simp [h]

theorem diag_eq (d : Bits n → ℂ) : Matrix.diagonal d = mono id d := by
  ext u v
  simp only [Matrix.diagonal_apply, mono, id]
  split_ifs with h <;> simp [h]

theorem cnot_eq (c t : Fin n) :
    cnotGate c t = mono (fun v => v + v c • unitBits t) (fun _ => 1) := rfl

theorem pauliMat_eq (p : PauliString n) :
    pauliMat p = mono (· + p.x) (fun v => Complex.I ^ p.phase.val * signOf (p.z ⬝ᵥ v)) := by
  rw [pauliMat, xMat_eq, zMat_eq, mono_mul, smul_mono]
  apply mono_congr (fun v => rfl) (fun v => by simp)

/-! arithmetic -/

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  have : ∀ a : ZMod 2, a + a = 0 := by decide
  exact this a

theorem bits_add_self (x : Bits n) : x + x = 0 := by
  funext i
  exact zmod2_add_self (x i)

theorem bits_add_add_self (v x : Bits n) : v + x + x = v := by
  rw [add_assoc, bits_add_self, add_zero]

theorem signOf_add (a b : ZMod 2) : signOf (a + b) = signOf a * signOf b := by
  have h : ∀ a b : ZMod 2, (a + b = 0 ↔ (a = 0 ↔ b = 0)) := by decide
  unfold signOf
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · rw [if_pos ((h a b).2 (iff_of_true ha hb)), if_pos ha, if_pos hb]; ring
  · rw [if_neg (fun h' => hb (((h a b).1 h').1 ha)), if_pos ha, if_neg hb]; ring
  · rw [if_neg (fun h' => ha (((h a b).1 h').2 hb)), if_neg ha, if_pos hb]; ring
  · rw [if_pos ((h a b).2 (iff_of_false ha hb)), if_neg ha, if_neg hb]; ring

theorem signOf_zero : signOf 0 = 1 := by simp [signOf]

theorem signOf_mul_self (a : ZMod 2) : signOf a * signOf a = 1 := by
  unfold signOf; split_ifs <;> ring

theorem I_pow_mod (m : ℕ) : Complex.I ^ m = Complex.I ^ (m % 4) := by
  conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

theorem I_pow_val_add (a b : ZMod 4) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [ZMod.val_add, ← I_pow_mod, pow_add]

theorem I_pow_two_mul (s : ZMod 2) :
    Complex.I ^ ((2 : ZMod 4) * (s.val : ZMod 4)).val = signOf s := by
  have h : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  rcases h s with rfl | rfl
  · simp [signOf]
  · have e : ((2 : ZMod 4) * ((1 : ZMod 2).val : ZMod 4)).val = 2 := by decide
    rw [e]
    simp [signOf]

/-! Pauli algebra -/

def pmul (p q : PauliString n) : PauliString n :=
  ⟨p.phase + q.phase + 2 * ((p.z ⬝ᵥ q.x).val : ZMod 4), p.x + q.x, p.z + q.z⟩

theorem pauliMat_mul (p q : PauliString n) : pauliMat p * pauliMat q = pauliMat (pmul p q) := by
  rw [pauliMat_eq, pauliMat_eq, pauliMat_eq, mono_mul]
  apply mono_congr
  · intro v
    simp only [Function.comp, pmul]
    abel
  · intro v
    simp only [pmul]
    rw [I_pow_val_add, I_pow_val_add, I_pow_two_mul, dotProduct_add, add_dotProduct,
      signOf_add, signOf_add]
    ring

def pone : PauliString n := ⟨0, 0, 0⟩

theorem pauliMat_pone : pauliMat (pone : PauliString n) = 1 := by
  rw [pauliMat_eq, one_eq]
  apply mono_congr
  · intro v; simp [pone]
  · intro v; simp [pone, signOf]

def pinv (p : PauliString n) : PauliString n :=
  ⟨-p.phase + 2 * ((p.z ⬝ᵥ p.x).val : ZMod 4), p.x, p.z⟩

theorem pmul_pinv (p : PauliString n) : pmul p (pinv p) = pone := by
  obtain ⟨k, x, z⟩ := p
  simp only [pmul, pinv, pone, PauliString.mk.injEq]
  refine ⟨?_, bits_add_self x, bits_add_self z⟩
  have : (4 : ZMod 4) = 0 := by decide
  linear_combination ((z ⬝ᵥ x).val : ZMod 4) * this

theorem pauliMat_mul_pinv (p : PauliString n) : pauliMat p * pauliMat (pinv p) = 1 := by
  rw [pauliMat_mul, pmul_pinv, pauliMat_pone]

theorem pinv_pmul (p : PauliString n) : pmul (pinv p) p = pone := by
  obtain ⟨k, x, z⟩ := p
  simp only [pmul, pinv, pone, PauliString.mk.injEq]
  refine ⟨?_, bits_add_self x, bits_add_self z⟩
  have : (4 : ZMod 4) = 0 := by decide
  linear_combination ((z ⬝ᵥ x).val : ZMod 4) * this

/-- conjugation of a Pauli string by `CNOT_{c→t}` -/
def cnotP (c t : Fin n) (p : PauliString n) : PauliString n :=
  ⟨p.phase, p.x + p.x c • unitBits t, p.z + p.z t • unitBits c⟩

theorem unitBits_apply (t i : Fin n) : unitBits t i = if i = t then 1 else 0 := by
  simp [unitBits, Pi.single_apply]

theorem cnot_conj (c t : Fin n) (hct : c ≠ t) (p : PauliString n) :
    cnotGate c t * pauliMat p * cnotGate c t = pauliMat (cnotP c t p) := by
  rw [cnot_eq, pauliMat_eq, pauliMat_eq, mono_mul, mono_mul]
  have hc : unitBits t c = 0 := by rw [unitBits_apply, if_neg hct]
  apply mono_congr
  · intro v
    funext i
    simp only [Function.comp, cnotP, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, mul_zero,
      add_zero]
    generalize v i = a, v c = b, p.x i = d, p.x c = e, unitBits t i = f
    revert a b d e f
    decide
  · intro v
    simp only [cnotP, one_mul, mul_one]
    congr 2
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      unitBits, dotProduct_single, single_dotProduct, mul_one, one_mul]
    ring


/-! unitary group helpers -/

theorem ug_ext {U V : UG n} (h : (U : Op n) = (V : Op n)) : U = V := Subtype.ext h

theorem coe_mul (U V : UG n) : ((U * V : UG n) : Op n) = (U : Op n) * (V : Op n) := rfl
theorem coe_one : ((1 : UG n) : Op n) = 1 := rfl
theorem coe_inv (U : UG n) : ((U⁻¹ : UG n) : Op n) = star (U : Op n) := rfl

theorem coe_inv_mul (U : UG n) : ((U⁻¹ : UG n) : Op n) * (U : Op n) = 1 := by
  rw [← coe_mul, inv_mul_cancel, coe_one]

theorem coe_mul_inv (U : UG n) : (U : Op n) * ((U⁻¹ : UG n) : Op n) = 1 := by
  rw [← coe_mul, mul_inv_cancel, coe_one]

theorem coe_inv_eq {U : UG n} {M : Op n} (h : (U : Op n) * M = 1) :
    ((U⁻¹ : UG n) : Op n) = M := by
  calc ((U⁻¹ : UG n) : Op n) = ((U⁻¹ : UG n) : Op n) * ((U : Op n) * M) := by rw [h, mul_one]
    _ = M := by rw [← mul_assoc, coe_inv_mul, one_mul]

theorem star_xMat (x : Bits n) : star (xMat x) = xMat x := by
  ext u v
  simp only [Matrix.star_apply, xMat]
  by_cases h : u = v + x
  · rw [if_pos h, if_pos (by rw [h, bits_add_add_self])]; simp
  · rw [if_neg h, if_neg (fun h' => h (by rw [h', bits_add_add_self]))]; simp

theorem xMat_mul_self (x : Bits n) : xMat x * xMat x = 1 := by
  rw [xMat_eq, mono_mul, one_eq]
  exact mono_congr (fun v => bits_add_add_self v x) (fun v => by simp)

def xU (x : Bits n) : UG n := ⟨xMat x, by
  rw [Matrix.mem_unitaryGroup_iff, star_xMat, xMat_mul_self]⟩

theorem xU_coe (x : Bits n) : ((xU x : UG n) : Op n) = xMat x := rfl

theorem xU_mul_self (x : Bits n) : xU x * xU x = 1 := ug_ext (xMat_mul_self x)

theorem xU_inv (x : Bits n) : (xU x)⁻¹ = xU x := inv_eq_of_mul_eq_one_right (xU_mul_self x)

theorem exp_mul_star (ψ : ℝ) :
    Complex.exp (ψ * Complex.I) * star (Complex.exp (ψ * Complex.I)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

noncomputable def phaseU (ψ : ℝ) : UG n := ⟨Complex.exp (ψ * Complex.I) • 1, by
  rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one,
    exp_mul_star, one_smul]⟩

theorem phaseU_coe (ψ : ℝ) :
    ((phaseU ψ : UG n) : Op n) = Complex.exp (ψ * Complex.I) • 1 := rfl

theorem xMat_eq_pauli (x : Bits n) : xMat x = pauliMat (⟨0, x, 0⟩ : PauliString n) := by
  rw [pauliMat_eq, xMat_eq]
  exact mono_congr (fun v => rfl) (fun v => by simp [signOf])

/-! the Pauli group as a subgroup, and its normalizer -/

def PG (n : ℕ) : Subgroup (UG n) where
  carrier := pauliGroup n
  mul_mem' := by
    rintro U V ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨pmul p q, by rw [coe_mul, hp, hq, pauliMat_mul]⟩
  one_mem' := ⟨pone, by rw [coe_one, pauliMat_pone]⟩
  inv_mem' := by
    rintro U ⟨p, hp⟩
    exact ⟨pinv p, coe_inv_eq (by rw [hp, pauliMat_mul_pinv])⟩

theorem mem_PG {U : UG n} : U ∈ PG n ↔ U ∈ pauliGroup n := Iff.rfl

abbrev NP (n : ℕ) : Subgroup (UG n) := Subgroup.normalizer (pauliGroup n)

theorem PG_le_NP : PG n ≤ NP n := by
  intro g hg h
  constructor
  · intro hh
    exact (PG n).mul_mem ((PG n).mul_mem hg hh) ((PG n).inv_mem hg)
  · intro hh
    have e : h = g⁻¹ * (g * h * g⁻¹) * g := by group
    rw [e]
    exact (PG n).mul_mem ((PG n).mul_mem ((PG n).inv_mem hg) hh) hg

theorem mem_normalizer_of_invol {S : Set (UG n)} {g : UG n} (hg : g⁻¹ = g)
    (h : ∀ x ∈ S, g * x * g⁻¹ ∈ S) : g ∈ Subgroup.normalizer S := by
  intro x
  refine ⟨h x, fun hx => ?_⟩
  have h1 := h _ hx
  have hgg : g * g = 1 := by
    calc g * g = g * g⁻¹ := by rw [hg]
      _ = 1 := mul_inv_cancel g
  have e : g * (g * x * g⁻¹) * g⁻¹ = x := by
    rw [hg, show g * (g * x * g) * g = (g * g) * x * (g * g) by group, hgg, one_mul, mul_one]
  rwa [e] at h1

theorem inv_eq_self_of_mono {g : UG n} {σ : Bits n → Bits n}
    (hg : (g : Op n) = mono σ (fun _ => 1)) (hσ : ∀ v, σ (σ v) = v) : g⁻¹ = g := by
  have : g * g = 1 := by
    apply ug_ext
    rw [coe_mul, hg, mono_mul, coe_one, one_eq]
    exact mono_congr hσ (fun v => by simp)
  exact inv_eq_of_mul_eq_one_right this

theorem cnot_invol (c t : Fin n) (hct : c ≠ t) (v : Bits n) :
    (v + v c • unitBits t) + (v + v c • unitBits t) c • unitBits t = v := by
  have hc : unitBits t c = 0 := by rw [unitBits_apply, if_neg hct]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, mul_zero, add_zero]
  generalize v i = a, v c = b, unitBits t i = f
  revert a b f
  decide

theorem gens_invol {g : UG n} (hg : g ∈ affineGens n) :
    ∃ σ : Bits n → Bits n, (g : Op n) = mono σ (fun _ => 1) ∧ ∀ v, σ (σ v) = v := by
  rcases hg with ⟨i, hi⟩ | ⟨c, t, hct, hg⟩
  · exact ⟨(· + unitBits i), hi, fun v => bits_add_add_self v _⟩
  · exact ⟨_, hg, cnot_invol c t hct⟩

theorem gens_inv {g : UG n} (hg : g ∈ affineGens n) : g⁻¹ = g := by
  obtain ⟨σ, h1, h2⟩ := gens_invol hg
  exact inv_eq_self_of_mono h1 h2

theorem gens_mem_NP {g : UG n} (hg : g ∈ affineGens n) : g ∈ NP n := by
  rcases hg with ⟨i, hi⟩ | ⟨c, t, hct, hg'⟩
  · apply PG_le_NP
    exact ⟨⟨0, unitBits i, 0⟩, by rw [hi, xGate, xMat_eq_pauli]⟩
  · have hinv : g⁻¹ = g := gens_inv (Or.inr ⟨c, t, hct, hg'⟩)
    apply mem_normalizer_of_invol hinv
    rintro x ⟨p, hp⟩
    refine ⟨cnotP c t p, ?_⟩
    rw [hinv, coe_mul, coe_mul, hg', hp, cnot_conj c t hct]

theorem affine_le_NP : affineGroup n ≤ NP n :=
  (Subgroup.closure_le _).2 (fun _ hg => gens_mem_NP hg)

/-! closure properties of the hierarchy -/

theorem phaseU_mul_phaseU (a b : ℝ) : (phaseU a : UG n) * phaseU b = phaseU (a + b) := by
  apply ug_ext
  rw [coe_mul, phaseU_coe, phaseU_coe, phaseU_coe, smul_mul_smul_comm, mul_one,
    ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem phaseU_zero : (phaseU 0 : UG n) = 1 := by
  apply ug_ext
  rw [phaseU_coe, coe_one]
  simp

theorem phaseU_comm (a : ℝ) (U : UG n) : (phaseU a : UG n) * U = U * phaseU a := by
  apply ug_ext
  rw [coe_mul, coe_mul, phaseU_coe, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

theorem conj_level : ∀ ℓ, ∀ g ∈ NP n, ∀ U ∈ cliffordLevel n ℓ,
    g * U * g⁻¹ ∈ cliffordLevel n ℓ := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    match ℓ with
    | 0 =>
      intro g _ U hU
      obtain ⟨ϕ, hU⟩ := hU
      refine ⟨ϕ, ?_⟩
      rw [coe_mul, coe_mul, hU, Matrix.mul_smul, mul_one, Matrix.smul_mul, coe_mul_inv]
    | 1 =>
      intro g hg U hU
      obtain ⟨ϕ, p, hU⟩ := hU
      have he : phaseU (-ϕ) * U ∈ pauliGroup n := by
        refine ⟨p, ?_⟩
        rw [coe_mul, phaseU_coe, hU, Matrix.smul_mul, one_mul, smul_smul, ← Complex.exp_add]
        simp
      obtain ⟨q, hq⟩ := (hg _).1 he
      refine ⟨ϕ, q, ?_⟩
      have e : g * U * g⁻¹ = phaseU ϕ * (g * (phaseU (-ϕ) * U) * g⁻¹) := by
        rw [show g * (phaseU (-ϕ) * U) * g⁻¹ = phaseU (-ϕ) * (g * U * g⁻¹) by
          rw [← mul_assoc g, ← phaseU_comm (-ϕ) g]; group]
        rw [← mul_assoc, phaseU_mul_phaseU, add_neg_cancel, phaseU_zero, one_mul]
      rw [e, coe_mul, phaseU_coe, hq, Matrix.smul_mul, one_mul]
    | ℓ + 2 =>
      intro g hg U hU e he
      have h1 : g⁻¹ * e * g⁻¹⁻¹ ∈ pauliGroup n := ((NP n).inv_mem hg e).1 he
      rw [inv_inv] at h1
      have h2 := hU _ h1
      have h3 := ih (ℓ + 1) (by omega) g hg _ h2
      have e' : g * U * g⁻¹ * e * (g * U * g⁻¹)⁻¹ = g * (U * (g⁻¹ * e * g) * U⁻¹) * g⁻¹ := by
        group
      rw [e']
      exact h3

theorem pauli_mul_level : ∀ m, ∀ U ∈ cliffordLevel n (m+1), ∀ e ∈ pauliGroup n,
    e * U ∈ cliffordLevel n (m+1) := by
  intro m
  cases m with
  | zero =>
    intro U hU e he
    obtain ⟨ϕ, p, hU⟩ := hU
    obtain ⟨q, hq⟩ := he
    exact ⟨ϕ, pmul q p, by rw [coe_mul, hq, hU, Matrix.mul_smul, pauliMat_mul]⟩
  | succ m =>
    intro U hU e he f hf
    have h1 := hU f hf
    have h2 := conj_level (m+1) e (PG_le_NP he) _ h1
    have e' : e * U * f * (e * U)⁻¹ = e * (U * f * U⁻¹) * e⁻¹ := by group
    rw [e']
    exact h2

theorem level_of_pauli_mul {m : ℕ} {U e : UG n} (he : e ∈ pauliGroup n)
    (h : e * U ∈ cliffordLevel n (m+1)) : U ∈ cliffordLevel n (m+1) := by
  have := pauli_mul_level m _ h e⁻¹ ((PG n).inv_mem he)
  rwa [inv_mul_cancel_left] at this

theorem level_mul_NP {m : ℕ} {U g : UG n} (hU : U ∈ cliffordLevel n (m+2)) (hg : g ∈ NP n) :
    U * g ∈ cliffordLevel n (m+2) := by
  intro e he
  have h1 : g * e * g⁻¹ ∈ pauliGroup n := (hg e).1 he
  have e' : U * g * e * (U * g)⁻¹ = U * (g * e * g⁻¹) * U⁻¹ := by group
  rw [e']
  exact hU _ h1

/-! diagonal unitaries -/

theorem diag_coe {D : UG n} (hD : IsDiagU D) :
    (D : Op n) = mono id (fun v => (D : Op n) v v) := by
  ext u v
  simp only [mono, id]
  by_cases h : u = v
  · subst h; simp
  · rw [if_neg h]; exact hD u v h

theorem isDiag_of_mono {D : UG n} {d : Bits n → ℂ} (h : (D : Op n) = mono id d) : IsDiagU D := by
  intro u v huv
  rw [h]
  simp [mono, huv]

theorem isDiag_one : IsDiagU (1 : UG n) := isDiag_of_mono (by rw [coe_one, one_eq])

theorem isDiag_mul {D E : UG n} (hD : IsDiagU D) (hE : IsDiagU E) : IsDiagU (D * E) :=
  isDiag_of_mono (by rw [coe_mul, diag_coe hD, diag_coe hE, mono_mul]; rfl)

theorem isDiag_inv {D : UG n} (hD : IsDiagU D) : IsDiagU D⁻¹ := by
  intro u v huv
  rw [coe_inv, Matrix.star_apply, hD v u (Ne.symm huv), star_zero]

theorem diag_comm {D E : UG n} (hD : IsDiagU D) (hE : IsDiagU E) : D * E = E * D := by
  apply ug_ext
  rw [coe_mul, coe_mul, diag_coe hD, diag_coe hE, mono_mul, mono_mul]
  exact mono_congr (fun v => rfl) (fun v => mul_comm _ _)

theorem isDiag_conj_perm {g D : UG n} {σ : Bits n → Bits n}
    (hg : (g : Op n) = mono σ (fun _ => 1)) (hσ : ∀ v, σ (σ v) = v) (hD : IsDiagU D) :
    IsDiagU (g * D * g⁻¹) := by
  rw [inv_eq_self_of_mono hg hσ]
  apply isDiag_of_mono (d := fun v => (D : Op n) (σ v) (σ v))
  rw [coe_mul, coe_mul, hg, diag_coe hD, mono_mul, mono_mul]
  exact mono_congr hσ (fun v => by simp [mono])

noncomputable def dshift (x : Bits n) (D : UG n) : UG n := xU x * D * xU x * D⁻¹

theorem isDiag_xconj (x : Bits n) {D : UG n} (hD : IsDiagU D) : IsDiagU (xU x * D * xU x) := by
  have := isDiag_conj_perm (g := xU x) (σ := (· + x)) (xU_coe x)
    (fun v => bits_add_add_self v x) hD
  rwa [xU_inv] at this

theorem isDiag_dshift (x : Bits n) {D : UG n} (hD : IsDiagU D) : IsDiagU (dshift x D) :=
  isDiag_mul (isDiag_xconj x hD) (isDiag_inv hD)

theorem conj_pauli_diag {D e : UG n} {p : PauliString n} (hD : IsDiagU D)
    (he : (e : Op n) = pauliMat p) : D * e * D⁻¹ = e * dshift p.x D := by
  have key : D * e = e * xU p.x * D * xU p.x := by
    apply ug_ext
    rw [coe_mul, coe_mul, coe_mul, coe_mul, he, xU_coe, diag_coe hD, pauliMat_eq, xMat_eq,
      mono_mul, mono_mul, mono_mul, mono_mul]
    apply mono_congr
    · intro v
      simp only [Function.comp, id]
      rw [bits_add_add_self]
    · intro v
      simp only [id, mul_one]
      rw [bits_add_add_self]
      ring
  calc D * e * D⁻¹ = (e * xU p.x * D * xU p.x) * D⁻¹ := by rw [key]
    _ = e * dshift p.x D := by simp only [dshift, mul_assoc]

theorem diag_level_iff {m : ℕ} {D : UG n} (hD : IsDiagU D) :
    D ∈ cliffordLevel n (m+2) ↔ ∀ x, dshift x D ∈ cliffordLevel n (m+1) := by
  constructor
  · intro h x
    have hxe : ((xU x : UG n) : Op n) = pauliMat (⟨0, x, 0⟩ : PauliString n) := by
      rw [xU_coe, xMat_eq_pauli]
    have hx : xU x ∈ pauliGroup n := ⟨⟨0, x, 0⟩, hxe⟩
    have h1 := h _ hx
    rw [conj_pauli_diag hD hxe] at h1
    exact level_of_pauli_mul hx h1
  · intro h e he
    obtain ⟨p, hp⟩ := he
    rw [conj_pauli_diag hD hp]
    exact pauli_mul_level m _ (h p.x) e ⟨p, hp⟩

theorem dshift_one (x : Bits n) : dshift x (1 : UG n) = 1 := by
  simp only [dshift, mul_one, inv_one, xU_mul_self]

theorem dshift_mul (x : Bits n) {D E : UG n} (hD : IsDiagU D) (hE : IsDiagU E) :
    dshift x (D * E) = dshift x D * dshift x E := by
  have hX : xU x * xU x = 1 := xU_mul_self x
  have hc : dshift x E * D⁻¹ = D⁻¹ * dshift x E :=
    diag_comm (isDiag_dshift x hE) (isDiag_inv hD)
  calc dshift x (D * E) = xU x * D * (xU x * xU x) * E * xU x * E⁻¹ * D⁻¹ := by
        rw [hX]; simp only [dshift, _root_.mul_inv_rev, mul_one, mul_assoc]
    _ = xU x * D * xU x * (dshift x E * D⁻¹) := by simp only [dshift, mul_assoc]
    _ = xU x * D * xU x * (D⁻¹ * dshift x E) := by rw [hc]
    _ = dshift x D * dshift x E := by simp only [dshift, mul_assoc]

theorem dshift_inv (x : Bits n) {D : UG n} (hD : IsDiagU D) :
    dshift x D⁻¹ = (dshift x D)⁻¹ := by
  have hc := diag_comm (isDiag_xconj x (isDiag_inv hD)) hD
  calc dshift x D⁻¹ = (xU x * D⁻¹ * xU x) * D := by simp only [dshift, inv_inv]
    _ = D * (xU x * D⁻¹ * xU x) := hc
    _ = (dshift x D)⁻¹ := by simp only [dshift, _root_.mul_inv_rev, inv_inv, xU_inv, mul_assoc]

theorem diag_group : ∀ ℓ, (1 : UG n) ∈ diagLevel n ℓ ∧
    (∀ D₁ ∈ diagLevel n ℓ, ∀ D₂ ∈ diagLevel n ℓ, D₁ * D₂ ∈ diagLevel n ℓ) ∧
    (∀ D ∈ diagLevel n ℓ, D⁻¹ ∈ diagLevel n ℓ) := by
  intro ℓ
  induction ℓ with
  | zero =>
    refine ⟨⟨⟨0, by simp⟩, isDiag_one⟩, ?_, ?_⟩
    · rintro D₁ ⟨⟨ϕ₁, h₁⟩, hd₁⟩ D₂ ⟨⟨ϕ₂, h₂⟩, hd₂⟩
      refine ⟨⟨ϕ₁ + ϕ₂, ?_⟩, isDiag_mul hd₁ hd₂⟩
      rw [coe_mul, h₁, h₂, smul_mul_smul_comm, mul_one, ← Complex.exp_add]
      congr 2
      push_cast; ring
    · rintro D ⟨⟨ϕ, h⟩, hd⟩
      refine ⟨⟨-ϕ, coe_inv_eq ?_⟩, isDiag_inv hd⟩
      rw [h, smul_mul_smul_comm, mul_one, ← Complex.exp_add]
      simp
  | succ ℓ ih =>
    cases ℓ with
    | zero =>
      refine ⟨⟨⟨0, pone, by rw [coe_one, pauliMat_pone]; simp⟩, isDiag_one⟩, ?_, ?_⟩
      · rintro D₁ ⟨⟨ϕ₁, p₁, h₁⟩, hd₁⟩ D₂ ⟨⟨ϕ₂, p₂, h₂⟩, hd₂⟩
        refine ⟨⟨ϕ₁ + ϕ₂, pmul p₁ p₂, ?_⟩, isDiag_mul hd₁ hd₂⟩
        rw [coe_mul, h₁, h₂, smul_mul_smul_comm, pauliMat_mul, ← Complex.exp_add]
        congr 2
        push_cast; ring
      · rintro D ⟨⟨ϕ, p, h⟩, hd⟩
        refine ⟨⟨-ϕ, pinv p, coe_inv_eq ?_⟩, isDiag_inv hd⟩
        rw [h, smul_mul_smul_comm, pauliMat_mul_pinv, ← Complex.exp_add]
        simp
    | succ m =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      refine ⟨⟨(diag_level_iff isDiag_one).2 (fun x => by rw [dshift_one]; exact ih1.1),
        isDiag_one⟩, ?_, ?_⟩
      · rintro D₁ ⟨h₁, hd₁⟩ D₂ ⟨h₂, hd₂⟩
        refine ⟨(diag_level_iff (isDiag_mul hd₁ hd₂)).2 (fun x => ?_), isDiag_mul hd₁ hd₂⟩
        rw [dshift_mul x hd₁ hd₂]
        exact (ih2 _ ⟨(diag_level_iff hd₁).1 h₁ x, isDiag_dshift x hd₁⟩ _
          ⟨(diag_level_iff hd₂).1 h₂ x, isDiag_dshift x hd₂⟩).1
      · rintro D ⟨h, hd⟩
        refine ⟨(diag_level_iff (isDiag_inv hd)).2 (fun x => ?_), isDiag_inv hd⟩
        rw [dshift_inv x hd]
        exact (ih3 _ ⟨(diag_level_iff hd).1 h x, isDiag_dshift x hd⟩).1

/-! normalizers of `D(ℓ)` -/

theorem gens_mem_normD (ℓ : ℕ) {g : UG n} (hg : g ∈ affineGens n) :
    g ∈ Subgroup.normalizer (diagLevel n ℓ) := by
  obtain ⟨σ, h1, h2⟩ := gens_invol hg
  apply mem_normalizer_of_invol (gens_inv hg)
  rintro D ⟨hD, hd⟩
  exact ⟨conj_level ℓ g (gens_mem_NP hg) D hD, isDiag_conj_perm h1 h2 hd⟩

theorem affine_le_normD (ℓ : ℕ) : affineGroup n ≤ Subgroup.normalizer (diagLevel n ℓ) :=
  (Subgroup.closure_le _).2 (fun _ hg => gens_mem_normD ℓ hg)

theorem ad_le_normD (ℓ : ℕ) : adGroup n ℓ ≤ Subgroup.normalizer (diagLevel n ℓ) := by
  apply (Subgroup.closure_le _).2
  rintro g (hg | hg)
  · exact gens_mem_normD ℓ hg
  · intro h
    have hgd := hg.2
    constructor
    · intro hh
      have e : g * h * g⁻¹ = h := by rw [diag_comm hgd hh.2, mul_inv_cancel_right]
      rw [e]
      exact hh
    · intro hh
      have hk := hh.2
      have e1 : g⁻¹ * (g * h * g⁻¹) * g = h := by group
      have e2 : g⁻¹ * (g * h * g⁻¹) * g = g * h * g⁻¹ := by
        rw [diag_comm (isDiag_inv hgd) hk, inv_mul_cancel_right]
      rw [← e1, e2]
      exact hh

/-! elements of the affine group are permutation matrices -/

def IsPermU (U : UG n) : Prop := ∃ π : Bits n → Bits n, (U : Op n) = mono π (fun _ => 1)

theorem affine_perm (U : UG n) (hU : U ∈ affineGroup n) : IsPermU U ∧ IsPermU U⁻¹ := by
  unfold affineGroup at hU
  induction hU using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨σ, h1, h2⟩ := gens_invol hg
    rw [gens_inv hg]
    exact ⟨⟨σ, h1⟩, ⟨σ, h1⟩⟩
  | one => exact ⟨⟨id, by rw [coe_one, one_eq]⟩, ⟨id, by rw [inv_one, coe_one, one_eq]⟩⟩
  | mul U V _ _ hU hV =>
    obtain ⟨⟨π, hπ⟩, ⟨π', hπ'⟩⟩ := hU
    obtain ⟨⟨σ, hσ⟩, ⟨σ', hσ'⟩⟩ := hV
    refine ⟨⟨π ∘ σ, ?_⟩, ⟨σ' ∘ π', ?_⟩⟩
    · rw [coe_mul, hπ, hσ, mono_mul]
      exact mono_congr (fun _ => rfl) (fun _ => by simp)
    · rw [_root_.mul_inv_rev, coe_mul, hσ', hπ', mono_mul]
      exact mono_congr (fun _ => rfl) (fun _ => by simp)
  | inv U _ hU =>
    rw [inv_inv]
    exact ⟨hU.2, hU.1⟩

theorem diag_perm_eq_one {U : UG n} (hd : IsDiagU U) (hp : IsPermU U) : U = 1 := by
  obtain ⟨π, hπ⟩ := hp
  have hπid : ∀ v, π v = v := by
    intro v
    by_contra h
    have := hd (π v) v h
    rw [hπ] at this
    simp [mono] at this
  apply ug_ext
  rw [hπ, coe_one, one_eq]
  exact mono_congr hπid (fun _ => rfl)

theorem diag_inter {ℓ : ℕ} {U : UG n} (hD : U ∈ diagLevel n ℓ) (hA : U ∈ affineGroup n) :
    U = 1 :=
  diag_perm_eq_one hD.2 (affine_perm U hA).1

theorem affine_le_ad (ℓ : ℕ) : affineGroup n ≤ adGroup n ℓ :=
  Subgroup.closure_mono Set.subset_union_left

theorem exists_DA (ℓ : ℕ) (U : UG n) (hU : U ∈ adGroup n ℓ) :
    ∃ D ∈ diagLevel n ℓ, ∃ A ∈ affineGroup n, U = D * A := by
  obtain ⟨g1, g2, g3⟩ := diag_group (n := n) ℓ
  unfold adGroup at hU
  induction hU using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with hg | hg
    · exact ⟨1, g1, g, Subgroup.subset_closure hg, by rw [one_mul]⟩
    · exact ⟨g, hg, 1, one_mem _, by rw [mul_one]⟩
  | one => exact ⟨1, g1, 1, one_mem _, by rw [mul_one]⟩
  | mul U V _ _ hU hV =>
    obtain ⟨D₁, hD₁, A₁, hA₁, rfl⟩ := hU
    obtain ⟨D₂, hD₂, A₂, hA₂, rfl⟩ := hV
    have h := (affine_le_normD ℓ hA₁ D₂).1 hD₂
    exact ⟨D₁ * (A₁ * D₂ * A₁⁻¹), g2 _ hD₁ _ h, A₁ * A₂, mul_mem hA₁ hA₂, by group⟩
  | inv U _ hU =>
    obtain ⟨D, hD, A, hA, rfl⟩ := hU
    have h := (affine_le_normD ℓ (inv_mem hA) D⁻¹).1 (g3 _ hD)
    exact ⟨A⁻¹ * D⁻¹ * A⁻¹⁻¹, h, A⁻¹, inv_mem hA, by group⟩

end P2M_835225b9

open P2M_835225b9 in
theorem solution (n ℓ : ℕ) :
    ((1 : UG n) ∈ diagLevel n ℓ ∧
      (∀ D₁ ∈ diagLevel n ℓ, ∀ D₂ ∈ diagLevel n ℓ, D₁ * D₂ ∈ diagLevel n ℓ) ∧
      (∀ D ∈ diagLevel n ℓ, D⁻¹ ∈ diagLevel n ℓ) ∧
      (∀ D₁ ∈ diagLevel n ℓ, ∀ D₂ ∈ diagLevel n ℓ, D₁ * D₂ = D₂ * D₁)) ∧
    (∀ A ∈ affineGroup n, (fun D => A * D * A⁻¹) '' diagLevel n ℓ = diagLevel n ℓ) ∧
    (∀ U ∈ adGroup n ℓ, ∀ D ∈ diagLevel n ℓ, U * D * U⁻¹ ∈ diagLevel n ℓ) ∧
    (∀ U : UG n, U ∈ diagLevel n ℓ → U ∈ affineGroup n → U = 1) ∧
    (∀ D ∈ diagLevel n ℓ, ∀ A ∈ affineGroup n, D * A ∈ adGroup n ℓ) ∧
    (∀ U ∈ adGroup n ℓ, ∃! DA : UG n × UG n,
      DA.1 ∈ diagLevel n ℓ ∧ DA.2 ∈ affineGroup n ∧ U = DA.1 * DA.2) ∧
    (∀ U ∈ adGroup n ℓ, ∃! AD : UG n × UG n,
      AD.1 ∈ affineGroup n ∧ AD.2 ∈ diagLevel n ℓ ∧ U = AD.1 * AD.2) ∧
    (2 ≤ ℓ → ∀ U ∈ adGroup n ℓ, U ∈ cliffordLevel n ℓ) := by
  obtain ⟨g1, g2, g3⟩ := diag_group (n := n) ℓ
  refine ⟨⟨g1, g2, g3, fun D₁ h₁ D₂ h₂ => diag_comm h₁.2 h₂.2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `A` normalizes `D(ℓ)`
    intro A hA
    ext D
    constructor
    · rintro ⟨D', hD', rfl⟩
      exact (affine_le_normD ℓ hA D').1 hD'
    · intro hD
      refine ⟨A⁻¹ * D * A, ?_, by simp only; group⟩
      have := (affine_le_normD ℓ (inv_mem hA) D).1 hD
      rwa [inv_inv] at this
  · intro U hU D hD
    exact (ad_le_normD ℓ hU D).1 hD
  · intro U hD hA
    exact diag_inter hD hA
  · intro D hD A hA
    exact mul_mem (Subgroup.subset_closure (Or.inr hD)) (affine_le_ad ℓ hA)
  · intro U hU
    obtain ⟨D, hD, A, hA, rfl⟩ := exists_DA ℓ U hU
    refine ⟨(D, A), ⟨hD, hA, rfl⟩, ?_⟩
    rintro ⟨D', A'⟩ ⟨hD', hA', h⟩
    dsimp only at hD' hA' h
    have e : D'⁻¹ * D = A' * A⁻¹ := by
      calc D'⁻¹ * D = D'⁻¹ * (D * A) * A⁻¹ := by group
        _ = D'⁻¹ * (D' * A') * A⁻¹ := by rw [h]
        _ = A' * A⁻¹ := by group
    have h1 : D'⁻¹ * D ∈ diagLevel n ℓ := g2 _ (g3 _ hD') _ hD
    have h2 : D'⁻¹ * D ∈ affineGroup n := by rw [e]; exact mul_mem hA' (inv_mem hA)
    have h3 : D'⁻¹ * D = 1 := diag_inter h1 h2
    have hDD : D' = D := (inv_mul_eq_one.1 h3)
    have hAA : A' = A := by
      rw [h3] at e
      exact (mul_inv_eq_one.1 e.symm)
    rw [hDD, hAA]
  · intro U hU
    obtain ⟨D, hD, A, hA, rfl⟩ := exists_DA ℓ U hU
    have hD' : A⁻¹ * D * A ∈ diagLevel n ℓ := by
      have := (affine_le_normD ℓ (inv_mem hA) D).1 hD
      rwa [inv_inv] at this
    refine ⟨(A, A⁻¹ * D * A), ⟨hA, hD', by group⟩, ?_⟩
    rintro ⟨A', D'⟩ ⟨hA', hD'', h⟩
    dsimp only at hA' hD'' h
    have e : A'⁻¹ * A = D' * (A⁻¹ * D * A)⁻¹ := by
      calc A'⁻¹ * A = A'⁻¹ * (D * A) * (A⁻¹ * D * A)⁻¹ := by group
        _ = A'⁻¹ * (A' * D') * (A⁻¹ * D * A)⁻¹ := by rw [h]
        _ = D' * (A⁻¹ * D * A)⁻¹ := by group
    have h1 : A'⁻¹ * A ∈ affineGroup n := mul_mem (inv_mem hA') hA
    have h2 : A'⁻¹ * A ∈ diagLevel n ℓ := by rw [e]; exact g2 _ hD'' _ (g3 _ hD')
    have h3 : A'⁻¹ * A = 1 := diag_inter h2 h1
    have hAA : A' = A := inv_mul_eq_one.1 h3
    have hDD : D' = A⁻¹ * D * A := by
      rw [h3] at e
      exact mul_inv_eq_one.1 e.symm
    rw [hAA, hDD]
  · intro hℓ U hU
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
    obtain ⟨D, hD, A, hA, rfl⟩ := exists_DA (m+2) U hU
    exact level_mul_NP hD.1 (affine_le_NP hA)

