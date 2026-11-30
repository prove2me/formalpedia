-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.explicit_exponent_uniform_input_size_conversion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T06:05:18.798375+00:00
-- url     : https://prove2.me/submissions/72148745-a095-4c54-9eda-3b68032081e4

import Definitions.hex_f7.hex_bc.Def_StudentTeacher976_Adaptivity_InputConversion
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Theorems.hex_71.hex_d3.Thm_StudentTeacher976_Adaptivity_least_monotone_uniform_input_size_conversion

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.FixedPointExponentBound

/-- Quantitative form of AppendixA's size-gap estimate at an actual positive zero. -/
theorem bound (g : ℕ→ℕ) (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → (g s : ℝ)≤(s : ℝ)^(1-ε))
    (n k : ℕ) (hn : 0<n) (hk : 0<k) (hfix : k=g (n*k)) :
    (k : ℝ)≤(n : ℝ)^((1-ε)/ε) := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hkR : (0 : ℝ)<k := by exact_mod_cast hk
  have h := hbound (n*k) (Nat.mul_pos hn hk)
  rw [←hfix,Nat.cast_mul,Real.mul_rpow hnR.le hkR.le] at h
  have hpow : (k : ℝ)^ε≤(n : ℝ)^(1-ε) := by
    refine _root_.le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hkR (1-ε))
    calc
      (k : ℝ)^ε*(k : ℝ)^(1-ε)=(k : ℝ) := by
        rw [←Real.rpow_add hkR]
        simp
      _≤(n : ℝ)^(1-ε)*(k : ℝ)^(1-ε) := h
  have he : ε*(1/ε)=1 := by field_simp [ne_of_gt hε]
  calc
    (k : ℝ)=((k : ℝ)^ε)^(1/ε) := by
      rw [←Real.rpow_mul hkR.le,he,Real.rpow_one]
    _≤((n : ℝ)^(1-ε))^(1/ε) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hkR.le ε) hpow (by positivity)
    _=(n : ℝ)^((1-ε)/ε) := by
      rw [←Real.rpow_mul hnR.le]
      simp only [div_eq_mul_inv,one_mul]
end StudentTeacher976.Adaptivity.FixedPointExponentBound
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.ExponentSizeConversion
 theorem conversion (g : ℕ→ℕ) (hpoly : PolyTimeLength g) (hg : Monotone g)
    (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → 1≤g s ∧ (g s : ℝ)≤(s : ℝ)^(1-ε)) :
    ∃(d : ℕ)(p m : ℕ→ℕ),PolyTimeLength p ∧ PolyTimeLength m ∧
      (∀n,1≤p n ∧ p n≤(n+1)^d ∧ m n=n*p n) ∧
      Monotone p ∧ StrictMono m ∧
      (∀n : ℕ,0<n → g n≤p n ∧ p n=g (m n) ∧
        ∀k : ℕ,0<k → k=g (n*k) → p n≤k) ∧
      (∀n : ℕ,0<n → (p n : ℝ)≤(n : ℝ)^((1-ε)/ε)) ∧
      ((∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤g n) →
        ∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤p n) := by
  obtain ⟨d,p,m,hp,hm,hb,hmono,hstrict,hfix,hgrow⟩ :=
    least_monotone_uniform_input_size_conversion g hpoly hg ε hε hbound
  refine ⟨d,p,m,hp,hm,hb,hmono,hstrict,hfix,?_,hgrow⟩
  intro n hn
  apply FixedPointExponentBound.bound g ε hε (fun s hs=>(hbound s hs).2) n (p n) hn
    (by have := (hb n).1;omega)
  have hf : p n=g (m n) := (hfix n hn).2.1
  rwa [(hb n).2.2] at hf
end StudentTeacher976.Adaptivity.ExponentSizeConversion
end

section
open StudentTeacher976.Adaptivity
theorem solution (g : ℕ→ℕ) (hpoly : PolyTimeLength g) (hg : Monotone g)
    (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → 1≤g s ∧ (g s : ℝ)≤(s : ℝ)^(1-ε)) :
    ∃(d : ℕ)(p m : ℕ→ℕ),PolyTimeLength p ∧ PolyTimeLength m ∧
      (∀n,1≤p n ∧ p n≤(n+1)^d ∧ m n=n*p n) ∧
      Monotone p ∧ StrictMono m ∧
      (∀n : ℕ,0<n → g n≤p n ∧ p n=g (m n) ∧
        ∀k : ℕ,0<k → k=g (n*k) → p n≤k) ∧
      (∀n : ℕ,0<n → (p n : ℝ)≤(n : ℝ)^((1-ε)/ε)) ∧
      ((∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤g n) →
        ∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤p n) := ExponentSizeConversion.conversion g hpoly hg ε hε hbound
end
