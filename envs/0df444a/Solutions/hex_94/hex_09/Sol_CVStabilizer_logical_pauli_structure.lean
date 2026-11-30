-- Prove2me | solution 1 for CVStabilizer.logical_pauli_structure
-- status  : ACCEPTED   (prove)
-- author  : @Anders Rodem
-- created : 2026-11-29T14:29:42.786548+00:00
-- url     : https://prove2.me/submissions/65a5bd88-9767-4446-8ec2-5edfaaf8143d

import Definitions.hex_d7.hex_7e.Def_CVStabilizer_Weyl
open CVStabilizer

private theorem swapForm {n : ℕ} (a b : PhaseSpace n) : omega n a b = -omega n b a := by
  simp only [omega_apply, ← Finset.sum_neg_distrib, neg_sub]

private theorem productLaw {n : ℕ} (v w : PhaseSpace n) :
    weyl v ∘ weyl w =
      (fun ψ => Complex.exp (((Real.pi * omega n v w / 2 : ℝ) : ℂ) * Complex.I) • ψ)
        ∘ weyl (v + w) := by
  funext ψ t
  simp only [weyl, Function.comp_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
    add_assoc, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
  congr 2
  simp only [omega_apply, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp_rw [mul_comm (w.2 _) (v.1 _)]
  ring

theorem solution (n m : ℕ) (x z : Fin m → PhaseSpace n)
    (hxx : ∀ i j, omega n (x i) (x j) = 0) (hzz : ∀ i j, omega n (z i) (z j) = 0)
    (hxz : ∀ i j, omega n (x i) (z j) = if i = j then 1 else 0) :
    let φ : PhaseSpace m → PhaseSpace n := fun a => ∑ i, (a.1 i • x i + a.2 i • z i)
    Function.Injective φ ∧
    (∀ a b, omega n (φ a) (φ b) = omega m a b) ∧
    (∀ a b, weyl (φ a) ∘ weyl (φ b) =
      (fun ψ => Complex.exp (((Real.pi * omega m a b / 2 : ℝ) : ℂ) * Complex.I) • ψ)
        ∘ weyl (φ (a + b))) ∧
    (∀ i, φ (Pi.single i 1, 0) = x i ∧ φ (0, Pi.single i 1) = z i) := by
  intro φ
  have coordX (a : PhaseSpace m) (j : Fin m) : omega n (φ a) (z j) = a.1 j := by
    simp [φ, map_sum, LinearMap.sum_apply, hxz, hzz, mul_ite]
  have coordZ (a : PhaseSpace m) (j : Fin m) : omega n (φ a) (x j) = -a.2 j := by
    have hzx (i : Fin m) : omega n (z i) (x j) = -(if j = i then 1 else 0) := by
      rw [swapForm, hxz]
    simp [φ, map_sum, LinearMap.sum_apply, hzx, hxx, mul_ite]
  have preserve (a b : PhaseSpace m) : omega n (φ a) (φ b) = omega m a b := by
    change omega n (φ a) (∑ i, (b.1 i • x i + b.2 i • z i)) = _
    rw [map_sum, omega_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_add, map_smul, map_smul, coordX, coordZ]
    simp only [smul_eq_mul]
    ring
  refine ⟨?_, preserve, ?_, ?_⟩
  · intro a b h
    exact Prod.ext (funext fun i => by rw [← coordX a i, h, coordX])
      (funext fun i => by linarith [coordZ a i, coordZ b i, congrArg (fun v => omega n v (x i)) h])
  · intro a b
    have h : φ (a + b) = φ a + φ b := by
      simp only [φ, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by abel
    rw [productLaw, preserve, h]
  · intro i
    simp [φ, Pi.single_apply, ite_smul]
