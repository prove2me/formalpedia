-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.subspace_tomography_time
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:55:54.220254+00:00
-- url     : https://prove2.me/submissions/bcd637b3-6f22-42a9-ac6c-a6178fcf0a32

import Mathlib
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning
namespace QuantumOnePCA369.PauliPCA
namespace TimeLib
open MITMSynthesis
set_option allowUnsafeReducibility true
attribute [local reducible] Matrix
theorem cost_bind {α β : Type} (x : Timed α) (f : α → Timed β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl
theorem val_bind {α β : Type} (x : Timed α) (f : α → Timed β) :
    (x >>= f).val = (f x.val).val := rfl
theorem cost_pure {α : Type} (a : α) : (pure a : Timed α).cost = 0 := rfl
theorem cost_op {α : Type} (a : α) : (op a).cost = 1 := rfl
theorem val_op {α : Type} (a : α) : (op a).val = a := rfl
theorem cost_tab {ι α : Type} [Fintype ι] (f : ι → Timed α) :
    (tab f).cost = ∑ i, ((f i).cost + 1) := rfl
theorem cost_sumC {ι β : Type} [Fintype ι] [AddCommMonoid β] (f : ι → Timed β) :
    (sumC f).cost = ∑ i, ((f i).cost + 1) := rfl
theorem cost_allC {ι : Type} [Fintype ι] (f : ι → Timed Bool) :
    (allC f).cost = ∑ i, ((f i).cost + 1) := rfl
theorem cost_ite {α : Type} (c : Prop) [Decidable c] (A B : Timed α) :
    (if c then A else B).cost = if c then A.cost else B.cost := by split <;> rfl
theorem cost_dite {α : Type} (c : Prop) [Decidable c] (A : c → Timed α) (B : ¬ c → Timed α) :
    (if h : c then A h else B h).cost = if h : c then (A h).cost else (B h).cost := by split <;> rfl
theorem cost_foldC {α β : Type} (f : β → α → Timed β) (c : ℕ) (hf : ∀ b a, (f b a).cost = c) :
    ∀ (l : List α) (b : β), (foldC f l b).cost = l.length * (c + 1)
  | [], b => by simp [foldC, cost_pure]
  | a :: as, b => by
    simp only [foldC, cost_bind, hf, cost_op, cost_foldC f c hf as, List.length_cons]
    ring
theorem cost_fwhtC {κ : Type} [Fintype κ] (c : ℂ) :
    ∀ (m : ℕ) (f : Bits m → κ → ℂ), (fwhtC c m f).cost = m * 2 ^ m * (2 * Fintype.card κ + 1)
  | 0, f => by simp [fwhtC, cost_pure]
  | m + 1, f => by
    simp only [fwhtC, cost_bind, cost_tab, cost_op, cost_fwhtC c m]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_pi, Fintype.card_fin,
      ZMod.card, Finset.prod_const]
    ring
theorem cost_eighC (ch : SpectralChooser) {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (eighC ch A).cost = d ^ 3 + 1 := rfl
theorem cost_funCalcC (ch : SpectralChooser) {d : ℕ} (g : ℝ → ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (funCalcC ch g A).cost = d ^ 3 + 1 + (d * 2 + (d * (d * 2 + 1) + (d * (d * 2 + 1) +
      d * (d * (d * 2 + 1) + 1)))) := by
  simp only [funCalcC, matMulC, conjTransposeC, cost_bind, cost_eighC]
  delta Matrix
  simp only [cost_bind, cost_tab, cost_op, cost_sumC]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin]
theorem cost_opNormC (ch : SpectralChooser) {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (opNormC ch A).cost = d ^ 3 + 1 + d * 2 := by
  simp only [opNormC, cost_bind, cost_eighC]
  rw [cost_foldC _ 1 (fun _ _ => rfl)]
  simp
theorem cost_findFirstC {N : ℕ} (ok : Fin (N + 1) → Bool) :
    (findFirstC ok).cost = (N + 1) * 2 + 1 := by
  simp only [findFirstC, cost_bind, cost_op]
  rw [cost_foldC _ 1 (fun _ _ => rfl)]
  simp
theorem cost_matSubC {ι κ : Type} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℂ) :
    (matSubC A B).cost = Fintype.card ι * (Fintype.card κ * 2 + 1) := by
  simp only [matSubC]; delta Matrix
  simp [cost_tab, cost_op, Finset.sum_const, Finset.card_univ]
theorem cost_matAddC {ι κ : Type} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℂ) :
    (matAddC A B).cost = Fintype.card ι * (Fintype.card κ * 2 + 1) := by
  simp only [matAddC]; delta Matrix
  simp [cost_tab, cost_op, Finset.sum_const, Finset.card_univ]
theorem cost_smulMatC {ι κ : Type} [Fintype ι] [Fintype κ] (c : ℂ) (A : Matrix ι κ ℂ) :
    (smulMatC c A).cost = Fintype.card ι * (Fintype.card κ * 2 + 1) := by
  simp only [smulMatC]; delta Matrix
  simp [cost_tab, cost_op, Finset.sum_const, Finset.card_univ]
theorem cost_conjTransposeC {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    (conjTransposeC A).cost = Fintype.card κ * (Fintype.card ι * 2 + 1) := by
  simp only [conjTransposeC]; delta Matrix
  simp [cost_tab, cost_op, Finset.sum_const, Finset.card_univ]
theorem cost_matMulC {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (A : Matrix ι κ ℂ)
    (B : Matrix κ μ ℂ) :
    (matMulC A B).cost = Fintype.card ι * (Fintype.card μ * (Fintype.card κ * 2 + 1) + 1) := by
  simp only [matMulC]; delta Matrix
  simp [cost_tab, cost_op, cost_sumC, Finset.sum_const, Finset.card_univ]
theorem cost_mulVecC {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) (v : κ → ℂ) :
    (mulVecC A v).cost = Fintype.card ι * (Fintype.card κ * 2 + 1) := by
  simp only [mulVecC]
  simp [cost_tab, cost_op, cost_sumC, Finset.sum_const, Finset.card_univ]
theorem sum_ite_le (N B : ℕ) (P : Fin N → Fin N → Prop) [∀ a b, Decidable (P a b)] :
    ∑ x, (∑ y, ((if P x y then B else 0) + 1) + 1) ≤ N * (N * (B + 1) + 1) := by
  calc ∑ x, (∑ y, ((if P x y then B else 0) + 1) + 1) ≤ ∑ _x : Fin N, (∑ _y : Fin N, (B + 1) + 1) := by
        gcongr with x _ y _
        split_ifs <;> omega
    _ = N * (N * (B + 1) + 1) := by simp
theorem cost_lepskii_le (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 δ : ℝ)
    (X : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    (lepskii ch d M βmin2 βmax2 δ X).cost ≤
      20 * (lepskiiI βmin2 βmax2 + 1) ^ 2 * (M + 1) * (d + 1) ^ 3 := by
  simp only [lepskii, cost_bind, cost_op, cost_pure]
  simp only [cost_bind, cost_tab, cost_op, cost_sumC, cost_allC, cost_ite, cost_funCalcC, cost_findFirstC,
    cost_matSubC, cost_smulMatC, cost_opNormC, cost_pure]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin]
  have h := sum_ite_le ((op (lepskiiI βmin2 βmax2)).val + 1) (d * (d * 2 + 1) + (d ^ 3 + 1 + d * 2 + (1 + 1)))
    (fun x y => x < y)
  simp only [val_op] at h ⊢
  generalize lepskiiI βmin2 βmax2 = I at h ⊢
  have key : 1 + (1 + ((I + 1) * (1 + (1 + (M * (1 + (d ^ 3 + 1 + (d * 2 + (d * (d * 2 + 1) + (d * (d * 2 + 1) + d * (d * (d * 2 + 1) + 1))))) + 1) + (d * (d * (M * (1 + 1) + 1) + 1) + d * (d * 2 + 1)))) + 1) + ((I + 1) * ((I + 1) * (d * (d * 2 + 1) + (d ^ 3 + 1 + d * 2 + (1 + 1)) + 1) + 1) + ((I + 1) * 2 + 1 + 0)))) ≤ 20 * (I + 1) ^ 2 * (M + 1) * (d + 1) ^ 3 :=
    Nat.le.intro (k := 20*I^2*M*d^3 + 60*I^2*M*d^2 + 60*I^2*M*d + 20*I^2*M + 19*I^2*d^3 + 58*I^2*d^2 + 57*I^2*d + 16*I^2 + 37*I*M*d^3 + 113*I*M*d^2 + 115*I*M*d + 37*I*M + 38*I*d^3 + 113*I*d^2 + 112*I*d + 26*I + 17*M*d^3 + 53*M*d^2 + 55*M*d + 17*M + 19*d^3 + 55*d^2 + 55*d + 7) (by ring)
  linarith
end TimeLib
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA
namespace TimeLib
open MITMSynthesis
set_option allowUnsafeReducibility true
attribute [local reducible] Matrix
theorem cost_alg2Round_le (ℓ m k₀ : ℕ) (A : Matrix (Fin m) (Fin m) (ZMod 2)) (c : Bits m)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) :
    (alg2Round ℓ m k₀ A c U).cost + 1 ≤ 40 * 2 ^ ℓ * 2 ^ m * (m + 1) ^ 2 * (k₀ + 1) ^ 2 := by
  simp only [alg2Round, cost_bind, cost_tab, cost_op, cost_sumC, cost_fwhtC]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_pi, Fintype.card_fin,
      ZMod.card, Finset.prod_const, Fintype.card_prod]
  obtain ⟨x, hx⟩ : ∃ x, 2 ^ m = x + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
  obtain ⟨y, hy⟩ : ∃ y, 2 ^ ℓ = y + 1 := ⟨2 ^ ℓ - 1, by have := Nat.one_le_two_pow (n := ℓ); omega⟩
  rw [hx, hy]
  exact Nat.le.intro (k := 40*k₀^2*m^2*x*y + 40*k₀^2*m^2*x + 40*k₀^2*m^2*y + 40*k₀^2*m^2 + 78*k₀^2*m*x*y + 78*k₀^2*m*x + 78*k₀^2*m*y + 78*k₀^2*m + 36*k₀^2*x*y + 36*k₀^2*x + 36*k₀^2*y + 36*k₀^2 + 80*k₀*m^2*x*y + 80*k₀*m^2*x + 80*k₀*m^2*y + 80*k₀*m^2 + 156*k₀*m*x*y + 156*k₀*m*x + 156*k₀*m*y + 156*k₀*m + 75*k₀*x*y + 75*k₀*x + 75*k₀*y + 75*k₀ + 40*m^2*x*y + 36*m^2*x + 40*m^2*y + 36*m^2 + 77*m*x*y + 71*m*x + 77*m*y + 71*m + 36*x*y + 31*x + 35*y + 29) (by ring)
theorem cost_alg2_le' (ℓ m k₀ R : ℕ) (A : Fin R → SymF2 m) (c : Fin R → Bits m)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) :
    (alg2 ℓ m k₀ R A c U).cost ≤ R * (40 * 2 ^ ℓ * 2 ^ m * (m + 1) ^ 2 * (k₀ + 1) ^ 2) := by
  have hcost : (alg2 ℓ m k₀ R A c U).cost =
      ∑ r : Fin R, ((alg2Round ℓ m k₀ (A r).1 (c r) U).cost + 1) := rfl
  rw [hcost]
  calc ∑ r : Fin R, ((alg2Round ℓ m k₀ (A r).1 (c r) U).cost + 1)
      ≤ ∑ _r : Fin R, 40 * 2 ^ ℓ * 2 ^ m * (m + 1) ^ 2 * (k₀ + 1) ^ 2 :=
        Finset.sum_le_sum (fun r _ => cost_alg2Round_le ℓ m k₀ (A r).1 (c r) U)
    _ = _ := by simp
theorem cost_alg2_le (n ℓ m k k₀ R : ℕ) (A : Fin R → SymF2 m) (c : Fin R → Bits m)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (hn : ℓ + m = n) (hk : 1 ≤ k) (hk0 : k₀ ≤ 2 * k) :
    (alg2 ℓ m k₀ R A c U).cost ≤ 360 * 2 ^ n * (n + 1) ^ 2 * k ^ 2 * R := by
  have hcost : (alg2 ℓ m k₀ R A c U).cost =
      ∑ r : Fin R, ((alg2Round ℓ m k₀ (A r).1 (c r) U).cost + 1) := rfl
  have h1 : (alg2 ℓ m k₀ R A c U).cost ≤ R * (40 * 2 ^ ℓ * 2 ^ m * (m + 1) ^ 2 * (k₀ + 1) ^ 2) := by
    rw [hcost]
    calc ∑ r : Fin R, ((alg2Round ℓ m k₀ (A r).1 (c r) U).cost + 1)
        ≤ ∑ _r : Fin R, 40 * 2 ^ ℓ * 2 ^ m * (m + 1) ^ 2 * (k₀ + 1) ^ 2 :=
          Finset.sum_le_sum (fun r _ => cost_alg2Round_le ℓ m k₀ (A r).1 (c r) U)
      _ = _ := by simp
  have h2 : 2 ^ ℓ * 2 ^ m = 2 ^ n := by rw [← pow_add, hn]
  have h3 : (m + 1) ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h4 : (k₀ + 1) ^ 2 ≤ 9 * k ^ 2 := by
    have : k₀ + 1 ≤ 3 * k := by omega
    calc (k₀ + 1) ^ 2 ≤ (3 * k) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 9 * k ^ 2 := by ring
  calc (alg2 ℓ m k₀ R A c U).cost ≤ R * (40 * 2 ^ ℓ * 2 ^ m * (m + 1) ^ 2 * (k₀ + 1) ^ 2) := h1
    _ = R * (40 * (2 ^ ℓ * 2 ^ m) * (m + 1) ^ 2 * (k₀ + 1) ^ 2) := by ring
    _ ≤ R * (40 * 2 ^ n * (n + 1) ^ 2 * (9 * k ^ 2)) := by rw [h2]; gcongr
    _ = 360 * 2 ^ n * (n + 1) ^ 2 * k ^ 2 * R := by ring
end TimeLib
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA
namespace TimeLib
open MITMSynthesis
set_option allowUnsafeReducibility true
attribute [local reducible] Matrix
theorem cost_alg3Rounds_le (n ℓ m k₀ R : ℕ) (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    (rnd : Fin R → SymF2 m × Bits m) (out : Fin R → Bits m → Bits ℓ → Bits n) :
    (alg3Rounds n ℓ m k₀ R U rnd out).cost ≤
      R * (80 * 2 ^ ℓ * 2 ^ m * (ℓ + m + 1) ^ 2 * (k₀ + 1) ^ 2) := by
  simp only [alg3Rounds, cost_bind, cost_tab, cost_op, cost_sumC]
  conv_lhs => arg 2; arg 2; ext i; arg 1; arg 2; arg 2; arg 2; rw [cost_foldC _
    (ℓ * 2 + (m * 2 + (1 + (k₀ * (k₀ * 2 + 1) + (k₀ * (k₀ * 2 + 1) + 1))))) (fun _ _ => by
    simp [cost_bind, cost_tab, cost_op, cost_sumC, cost_smulMatC, cost_matAddC])]
  simp only [Finset.length_toList, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_pi,
    Fintype.card_fin, ZMod.card, Finset.prod_const, Fintype.card_prod]
  have h2 := cost_alg2_le' ℓ m k₀ R (fun r => (rnd r).1) (fun r => (rnd r).2) U
  have h3 : R * (2 ^ m * (m * (m * (1 + 1) + 1 + 1) + 1) + (1 + (2 ^ ℓ * (k₀ * (k₀ * (1 + 1) + 1) + 1) +
      2 ^ m * 2 ^ ℓ * (ℓ * 2 + (m * 2 + (1 + (k₀ * (k₀ * 2 + 1) + (k₀ * (k₀ * 2 + 1) + 1)))) + 1))) + 1)
      ≤ R * (40 * 2 ^ ℓ * 2 ^ m * (ℓ + m + 1) ^ 2 * (k₀ + 1) ^ 2) := by
    apply Nat.mul_le_mul_left
    obtain ⟨x, hx⟩ : ∃ x, 2 ^ m = x + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
    obtain ⟨y, hy⟩ : ∃ y, 2 ^ ℓ = y + 1 := ⟨2 ^ ℓ - 1, by have := Nat.one_le_two_pow (n := ℓ); omega⟩
    rw [hx, hy]
    exact Nat.le.intro (k := 40*k₀^2*ℓ^2*x*y + 40*k₀^2*ℓ^2*x + 40*k₀^2*ℓ^2*y + 40*k₀^2*ℓ^2 + 80*k₀^2*ℓ*m*x*y + 80*k₀^2*ℓ*m*x + 80*k₀^2*ℓ*m*y + 80*k₀^2*ℓ*m + 80*k₀^2*ℓ*x*y + 80*k₀^2*ℓ*x + 80*k₀^2*ℓ*y + 80*k₀^2*ℓ + 40*k₀^2*m^2*x*y + 40*k₀^2*m^2*x + 40*k₀^2*m^2*y + 40*k₀^2*m^2 + 80*k₀^2*m*x*y + 80*k₀^2*m*x + 80*k₀^2*m*y + 80*k₀^2*m + 36*k₀^2*x*y + 36*k₀^2*x + 34*k₀^2*y + 34*k₀^2 + 80*k₀*ℓ^2*x*y + 80*k₀*ℓ^2*x + 80*k₀*ℓ^2*y + 80*k₀*ℓ^2 + 160*k₀*ℓ*m*x*y + 160*k₀*ℓ*m*x + 160*k₀*ℓ*m*y + 160*k₀*ℓ*m + 160*k₀*ℓ*x*y + 160*k₀*ℓ*x + 160*k₀*ℓ*y + 160*k₀*ℓ + 80*k₀*m^2*x*y + 80*k₀*m^2*x + 80*k₀*m^2*y + 80*k₀*m^2 + 160*k₀*m*x*y + 160*k₀*m*x + 160*k₀*m*y + 160*k₀*m + 78*k₀*x*y + 78*k₀*x + 77*k₀*y + 77*k₀ + 40*ℓ^2*x*y + 40*ℓ^2*x + 40*ℓ^2*y + 40*ℓ^2 + 80*ℓ*m*x*y + 80*ℓ*m*x + 80*ℓ*m*y + 80*ℓ*m + 78*ℓ*x*y + 78*ℓ*x + 78*ℓ*y + 78*ℓ + 40*m^2*x*y + 38*m^2*x + 40*m^2*y + 38*m^2 + 78*m*x*y + 76*m*x + 78*m*y + 76*m + 37*x*y + 36*x + 36*y + 33) (by ring)
  have h4 : (m + 1) ^ 2 ≤ (ℓ + m + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h5 : R * (40 * 2 ^ ℓ * 2 ^ m * (m + 1) ^ 2 * (k₀ + 1) ^ 2) ≤
      R * (40 * 2 ^ ℓ * 2 ^ m * (ℓ + m + 1) ^ 2 * (k₀ + 1) ^ 2) := by gcongr
  calc _ ≤ R * (40 * 2 ^ ℓ * 2 ^ m * (ℓ + m + 1) ^ 2 * (k₀ + 1) ^ 2) +
        R * (40 * 2 ^ ℓ * 2 ^ m * (ℓ + m + 1) ^ 2 * (k₀ + 1) ^ 2) := add_le_add (h2.trans h5) h3
    _ = _ := by ring
end TimeLib
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA
namespace TimeLib
open MITMSynthesis
set_option allowUnsafeReducibility true
attribute [local reducible] Matrix
theorem sum_lepskii_le (ch : SpectralChooser) (ℓ k₀ M : ℕ) (a b c : ℝ)
    (f : Bits ℓ → ℕ → Matrix (Fin k₀) (Fin k₀) ℂ) :
    ∑ s : Bits ℓ, ((lepskii ch k₀ M a b c (f s)).cost + 1) ≤
      2 ^ ℓ * (20 * (lepskiiI a b + 1) ^ 2 * (M + 1) * (k₀ + 1) ^ 3 + 1) := by
  calc _ ≤ ∑ _s : Bits ℓ, (20 * (lepskiiI a b + 1) ^ 2 * (M + 1) * (k₀ + 1) ^ 3 + 1) :=
        Finset.sum_le_sum (fun s _ => by
          have := cost_lepskii_le ch k₀ M a b c (f s)
          omega)
    _ = _ := by simp
theorem cost_alg3Decode_le (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ) (R : ℕ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (rnd : Fin R → SymF2 m × Bits m)
    (out : Fin R → Bits m → Bits ℓ → Bits n) :
    (alg3Decode ch n ℓ m k₀ k M p δ R U rnd out).cost ≤
      4 + R * (80 * 2 ^ ℓ * 2 ^ m * (ℓ + m + 1) ^ 2 * (k₀ + 1) ^ 2) +
        2 ^ ℓ * (20 * (lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) + 1) ^ 2 * (M + 1) * (k₀ + 1) ^ 3 + 1) := by
  simp only [alg3Decode, cost_bind, cost_op, cost_tab]
  have h1 := cost_alg3Rounds_le n ℓ m k₀ R U rnd out
  refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add h1 (sum_lepskii_le _ _ _ _ _ _ _ _)) 1) 1) 1) 1).trans ?_
  simp only [val_op]
  omega
end TimeLib
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA
namespace TimeLib
open MITMSynthesis
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem runTime_alg3_le (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (hn : ℓ + m = n)
    (rnd : Fin (alg3R ℓ k M p) → SymF2 m × Bits m)
    (out : Fin (alg3R ℓ k M p) × Bits m × Bits ℓ → Bits n) :
    (alg3Protocol ch n ℓ m k₀ k M p δ U).runTime rnd out ≤
      200 * 2 ^ n * (n + 1) ^ 2 * (M + 1) *
        (lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) + 1) ^ 2 * (k₀ + 1) ^ 3 := by
  have hR : alg3R ℓ k M p = 2 * M * lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) := rfl
  have hrt : (alg3Protocol ch n ℓ m k₀ k M p δ U).runTime rnd out =
      n * (alg3R ℓ k M p * (2 ^ m * 2 ^ ℓ)) + (alg3Decode ch n ℓ m k₀ k M p δ (alg3R ℓ k M p) U rnd
        (fun r x j => out (r, x, j))).cost := by
    have hc : Fintype.card (alg3Protocol ch n ℓ m k₀ k M p δ U).Copy = alg3R ℓ k M p * (2 ^ m * 2 ^ ℓ) := by
      rw [Fintype.card_congr' (α := (alg3Protocol ch n ℓ m k₀ k M p δ U).Copy) (β := Fin (alg3R ℓ k M p) × Bits m × Bits ℓ) rfl]
      simp [Fintype.card_prod]
    show n * Fintype.card _ + _ = _
    rw [hc]
    rfl
  rw [hrt]
  have hd := cost_alg3Decode_le ch n ℓ m k₀ k M p δ (alg3R ℓ k M p) U rnd (fun r x j => out (r, x, j))
  generalize (alg3Decode ch n ℓ m k₀ k M p δ (alg3R ℓ k M p) U rnd
    (fun r x j => out (r, x, j))).cost = D at hd ⊢
  rw [hR] at hd ⊢
  generalize lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) = I at hd ⊢
  have h2 : 2 ^ m * 2 ^ ℓ = 2 ^ n := by rw [← pow_add]; congr 1; omega
  have h3 : 2 ^ ℓ * 2 ^ m = 2 ^ n := by rw [← pow_add]; congr 1
  have hl : 2 ^ ℓ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlm : ℓ + m + 1 = n + 1 := by omega
  rw [mul_assoc 80 (2 ^ ℓ) (2 ^ m), h3, hlm] at hd
  rw [h2]
  have hl2 : 2 ^ ℓ * (20 * (I + 1) ^ 2 * (M + 1) * (k₀ + 1) ^ 3 + 1) ≤
      2 ^ n * (20 * (I + 1) ^ 2 * (M + 1) * (k₀ + 1) ^ 3 + 1) := Nat.mul_le_mul_right _ hl
  obtain ⟨x, hx⟩ : ∃ x, 2 ^ n = x + 1 := ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
  rw [hx] at hl2 hd ⊢
  have key : n * (2 * M * I * (x + 1)) + (4 + 2 * M * I * (80 * (x + 1) * (n + 1) ^ 2 * (k₀ + 1) ^ 2) +
      (x + 1) * (20 * (I + 1) ^ 2 * (M + 1) * (k₀ + 1) ^ 3 + 1)) ≤
      200 * (x + 1) * (n + 1) ^ 2 * (M + 1) * (I + 1) ^ 2 * (k₀ + 1) ^ 3 :=
    Nat.le.intro (k := 200*I^2*M*k₀^3*n^2*x + 200*I^2*M*k₀^3*n^2 + 400*I^2*M*k₀^3*n*x + 400*I^2*M*k₀^3*n + 180*I^2*M*k₀^3*x + 180*I^2*M*k₀^3 + 600*I^2*M*k₀^2*n^2*x + 600*I^2*M*k₀^2*n^2 + 1200*I^2*M*k₀^2*n*x + 1200*I^2*M*k₀^2*n + 540*I^2*M*k₀^2*x + 540*I^2*M*k₀^2 + 600*I^2*M*k₀*n^2*x + 600*I^2*M*k₀*n^2 + 1200*I^2*M*k₀*n*x + 1200*I^2*M*k₀*n + 540*I^2*M*k₀*x + 540*I^2*M*k₀ + 200*I^2*M*n^2*x + 200*I^2*M*n^2 + 400*I^2*M*n*x + 400*I^2*M*n + 180*I^2*M*x + 180*I^2*M + 200*I^2*k₀^3*n^2*x + 200*I^2*k₀^3*n^2 + 400*I^2*k₀^3*n*x + 400*I^2*k₀^3*n + 180*I^2*k₀^3*x + 180*I^2*k₀^3 + 600*I^2*k₀^2*n^2*x + 600*I^2*k₀^2*n^2 + 1200*I^2*k₀^2*n*x + 1200*I^2*k₀^2*n + 540*I^2*k₀^2*x + 540*I^2*k₀^2 + 600*I^2*k₀*n^2*x + 600*I^2*k₀*n^2 + 1200*I^2*k₀*n*x + 1200*I^2*k₀*n + 540*I^2*k₀*x + 540*I^2*k₀ + 200*I^2*n^2*x + 200*I^2*n^2 + 400*I^2*n*x + 400*I^2*n + 180*I^2*x + 180*I^2 + 400*I*M*k₀^3*n^2*x + 400*I*M*k₀^3*n^2 + 800*I*M*k₀^3*n*x + 800*I*M*k₀^3*n + 360*I*M*k₀^3*x + 360*I*M*k₀^3 + 1040*I*M*k₀^2*n^2*x + 1040*I*M*k₀^2*n^2 + 2080*I*M*k₀^2*n*x + 2080*I*M*k₀^2*n + 920*I*M*k₀^2*x + 920*I*M*k₀^2 + 880*I*M*k₀*n^2*x + 880*I*M*k₀*n^2 + 1760*I*M*k₀*n*x + 1760*I*M*k₀*n + 760*I*M*k₀*x + 760*I*M*k₀ + 240*I*M*n^2*x + 240*I*M*n^2 + 478*I*M*n*x + 478*I*M*n + 200*I*M*x + 200*I*M + 400*I*k₀^3*n^2*x + 400*I*k₀^3*n^2 + 800*I*k₀^3*n*x + 800*I*k₀^3*n + 360*I*k₀^3*x + 360*I*k₀^3 + 1200*I*k₀^2*n^2*x + 1200*I*k₀^2*n^2 + 2400*I*k₀^2*n*x + 2400*I*k₀^2*n + 1080*I*k₀^2*x + 1080*I*k₀^2 + 1200*I*k₀*n^2*x + 1200*I*k₀*n^2 + 2400*I*k₀*n*x + 2400*I*k₀*n + 1080*I*k₀*x + 1080*I*k₀ + 400*I*n^2*x + 400*I*n^2 + 800*I*n*x + 800*I*n + 360*I*x + 360*I + 200*M*k₀^3*n^2*x + 200*M*k₀^3*n^2 + 400*M*k₀^3*n*x + 400*M*k₀^3*n + 180*M*k₀^3*x + 180*M*k₀^3 + 600*M*k₀^2*n^2*x + 600*M*k₀^2*n^2 + 1200*M*k₀^2*n*x + 1200*M*k₀^2*n + 540*M*k₀^2*x + 540*M*k₀^2 + 600*M*k₀*n^2*x + 600*M*k₀*n^2 + 1200*M*k₀*n*x + 1200*M*k₀*n + 540*M*k₀*x + 540*M*k₀ + 200*M*n^2*x + 200*M*n^2 + 400*M*n*x + 400*M*n + 180*M*x + 180*M + 200*k₀^3*n^2*x + 200*k₀^3*n^2 + 400*k₀^3*n*x + 400*k₀^3*n + 180*k₀^3*x + 180*k₀^3 + 600*k₀^2*n^2*x + 600*k₀^2*n^2 + 1200*k₀^2*n*x + 1200*k₀^2*n + 540*k₀^2*x + 540*k₀^2 + 600*k₀*n^2*x + 600*k₀*n^2 + 1200*k₀*n*x + 1200*k₀*n + 540*k₀*x + 540*k₀ + 200*n^2*x + 200*n^2 + 400*n*x + 400*n + 179*x + 175) (by ring)
  refine le_trans (Nat.add_le_add_left (hd.trans (Nat.add_le_add_left hl2 _)) _) key
theorem lepskiiI_alg3_le (ℓ k : ℕ) (p : ℝ) (hk : 1 ≤ k) (hp : 0 < p) (hp2 : p ≤ 1 / 2) :
    (lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) : ℝ) + 1 ≤ 11 * Real.log (1 / p) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : Real.log 2 ≤ Real.log (1 / p) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hp]; linarith)
  have hlog2 := Real.log_two_gt_d9
  have hpos : 0 < alg3BetaMin ℓ k p := by unfold alg3BetaMin; positivity
  have hle : alg3BetaMax k / alg3BetaMin ℓ k p ≤ 8 / p ^ 2 := by
    unfold alg3BetaMax alg3BetaMin
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ p / 2 ^ ℓ := by positivity
    nlinarith
  have hlogb : Real.logb 2 (alg3BetaMax k / alg3BetaMin ℓ k p) ≤ 3 + 2 * Real.log (1 / p) / Real.log 2 := by
    have hq : 0 < alg3BetaMax k / alg3BetaMin ℓ k p := by unfold alg3BetaMax; positivity
    calc Real.logb 2 (alg3BetaMax k / alg3BetaMin ℓ k p) ≤ Real.logb 2 (8 / p ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) hq hle
      _ = 3 + 2 * Real.log (1 / p) / Real.log 2 := by
          rw [Real.logb, show (8 : ℝ) / p ^ 2 = 2 ^ 3 * (1 / p) ^ 2 by field_simp; norm_num,
            Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
          field_simp
          push_cast; ring
  have hceil : (lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) : ℝ) < 3 + 2 * Real.log (1 / p) / Real.log 2 + 1 := by
    unfold lepskiiI
    have hnn : 0 ≤ 3 + 2 * Real.log (1 / p) / Real.log 2 := by
      have : 0 ≤ Real.log (1 / p) := by linarith
      positivity
    calc (⌈Real.logb 2 (alg3BetaMax k / alg3BetaMin ℓ k p)⌉₊ : ℝ)
        ≤ ⌈3 + 2 * Real.log (1 / p) / Real.log 2⌉₊ := by exact_mod_cast Nat.ceil_mono hlogb
      _ < _ := Nat.ceil_lt_add_one hnn
  have hlpos : 0 < Real.log 2 := by linarith
  have h5 : 5 ≤ 5 * Real.log (1 / p) / Real.log 2 := by
    rw [le_div_iff₀ hlpos]; linarith
  have h7 : 7 * Real.log (1 / p) / Real.log 2 ≤ 11 * Real.log (1 / p) := by
    rw [div_le_iff₀ hlpos]; nlinarith
  have : 3 + 2 * Real.log (1 / p) / Real.log 2 + 1 + 1 ≤ 7 * Real.log (1 / p) / Real.log 2 := by
    have e : 7 * Real.log (1 / p) / Real.log 2 = 5 * Real.log (1 / p) / Real.log 2 + 2 * Real.log (1 / p) / Real.log 2 := by ring
    linarith
  linarith
end TimeLib
end QuantumOnePCA369.PauliPCA
open QuantumOnePCA369.PauliPCA in
theorem solution : ∃ C a : ℝ, ∀ (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ), ℓ + m = n → 0 < p → p ≤ 1 / 2 → 1 ≤ k →
    k₀ ≤ 2 * k → 1 ≤ M → ∀ (rnd : Fin (alg3R ℓ k M p) → SymF2 m × Bits m)
    (out : Fin (alg3R ℓ k M p) × Bits m × Bits ℓ → Bits n),
    ((alg3Protocol ch n ℓ m k₀ k M p δ U).runTime rnd out : ℝ) ≤
      C * 2 ^ n * (n + 1) ^ 2 * M * (k : ℝ) ^ a * Real.log (1 / p) ^ 2 := by
  refine ⟨1306800, 3, ?_⟩
  intro ch n ℓ m k₀ k M p δ U hn hp hp2 hk hk0 hM rnd out
  have h := TimeLib.runTime_alg3_le ch n ℓ m k₀ k M p δ U hn rnd out
  have hI := TimeLib.lepskiiI_alg3_le ℓ k p hk hp hp2
  have hR : ((alg3Protocol ch n ℓ m k₀ k M p δ U).runTime rnd out : ℝ) ≤
      200 * 2 ^ n * (n + 1) ^ 2 * (M + 1) *
        ((lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) : ℝ) + 1) ^ 2 * ((k₀ : ℝ) + 1) ^ 3 := by
    exact_mod_cast h
  rw [show ((k : ℝ) ^ (3 : ℝ)) = (k : ℝ) ^ (3 : ℕ) by rw [← Real.rpow_natCast]; norm_num]
  have hI0 : (0 : ℝ) ≤ (lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) : ℝ) + 1 := by positivity
  generalize ((lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) : ℕ) : ℝ) = I at hR hI hI0
  set L := Real.log (1 / p)
  have hk0R : (k₀ : ℝ) + 1 ≤ 3 * k := by
    have : (k₀ : ℝ) ≤ 2 * k := by exact_mod_cast hk0
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hMR : (M : ℝ) + 1 ≤ 2 * M := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  calc _ ≤ 200 * 2 ^ n * (n + 1) ^ 2 * (M + 1) * (I + 1) ^ 2 * ((k₀ : ℝ) + 1) ^ 3 := hR
    _ ≤ 200 * 2 ^ n * (n + 1) ^ 2 * (2 * M) * (11 * L) ^ 2 * (3 * (k : ℝ)) ^ 3 := by gcongr
    _ = _ := by ring
