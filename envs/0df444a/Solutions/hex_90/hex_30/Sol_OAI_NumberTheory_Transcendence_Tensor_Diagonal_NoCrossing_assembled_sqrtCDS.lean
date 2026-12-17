-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled_sqrtCDS
-- status  : ACCEPTED   (prove)
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:43:44.978115+00:00
-- url     : https://prove2.me/submissions/f7783900-ac9e-4352-b069-70019644f89f

import Definitions.hex_53.hex_64.Def_SqrtCDS_Grammar
import Definitions.hex_89.hex_cf.Def_SqrtCDS_Separator
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Fin
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Theorems.hex_84.hex_9d.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_CompressionImpliesPhaseA_assembled_sqrtCDS
import Theorems.hex_bb.hex_55.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_CompressionImpliesPhaseB_assembled_sqrtCDS
import Theorems.hex_95.hex_51.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_CrossingImpliesPatch_assembled_sqrtCDS
import Theorems.hex_a0.hex_4a.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_HostDiagonal_assembled_sqrtCDS
import Theorems.hex_64.hex_8d.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PatchImpliesCompression_assembled_sqrtCDS

-- vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Scale.lean

section

section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Scale

variable (s : Scale)

/-- There is a scale with arbitrarily many rounds. -/
theorem exists_large (t : ℕ) : ∃ s : Scale, t ≤ s.T := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ, horizon ≤ f := ⟨_, le_rfl⟩
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℕ, t ≤ u ∧ 2*f ≤ u := ⟨max _ _, le_max_left .., le_max_right ..⟩
  let a := 2^(u*2)
  have h : u < a := lt_of_le_of_lt (show u ≤ u*2 by omega) Nat.lt_two_pow_self
  refine ⟨⟨a, fun i => 2^(i*a), fun _ => rfl, f, hf, by omega, ?_⟩, hu.trans h.le⟩
  change (2^(u*2))^f < 2^(1*a)
  rw [← Nat.pow_mul, Nat.one_mul]
  apply Nat.pow_lt_pow_right (by decide)
  rw [Nat.mul_assoc]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left u hu')
  calc
    u * u < 2^u * 2^u := Nat.mul_self_lt_mul_self Nat.lt_two_pow_self
    _ = a := by rw [← Nat.pow_add, ← Nat.mul_two]

end Scale
end Diagonal
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Near.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Near

variable {ε δ x y z : ℝ}

theorem trans (h : Near ε x y) (j : Near δ y z) : Near (ε + δ) x z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := j
  refine ⟨a+b, ?_⟩
  rw [Int.cast_add,
    show x-z-2*((a:ℝ)+b) = (x-y-2*a)+(y-z-2*b) by linarith]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

variable {ι : Type*} {s : Finset ι} {e f g : ι → ℝ}

theorem diag (h : Near ε x y) (hd : x = 1 + y) : 1 ≤ ε := by
  obtain ⟨i, hi⟩ := h
  rw [hd, add_sub_cancel_right] at hi
  suffices j : 1 ≤ |1 - 2*i| from le_trans (by exact_mod_cast j) hi
  rw [le_abs]
  omega

end Near
end Diagonal
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Final.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

theorem diagonal_impossible (diag : HostDiagonal) (a : PhaseA) (b : PhaseB) : False := by
  obtain ⟨ta,a⟩ := a
  obtain ⟨tb,b⟩ := b
  obtain ⟨s,hs⟩ := Scale.exists_large (max ta tb)
  obtain ⟨ha,hb⟩ := max_le_iff.mp hs
  obtain ⟨F,hF,hdiag⟩ := diag s
  obtain ⟨A,As,Af,f⟩ := a s ha F hF
  obtain ⟨B,Bs,Bf,g⟩ := b s hb A As Af
  obtain ⟨x,hx⟩ := hdiag B Bs Bf
  have := ((f x).trans (g x)).diag hx
  norm_num at this

theorem NoCrossing.assemblyStep
    (diag : HostDiagonal) (patch : CrossingImpliesPatch)
    (compress : PatchImpliesCompression)
    (a : CompressionImpliesPhaseA)
    (b : CompressionImpliesPhaseB) :
    NoCrossing := by
  constructor
  intro crossing
  have h := compress (patch crossing)
  exact diagonal_impossible diag (a h) (b h)

end Diagonal
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end



theorem solution :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled_sqrtCDS)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled_sqrtCDS)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled_sqrtCDS)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled_sqrtCDS)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled_sqrtCDS)
