-- Prove2me | solution 1 for QuantumChannel.nonneg_apply_eq_zero_of_inner_self_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:37:32.014192+00:00
-- url     : https://prove2.me/submissions/542b1c2c-7912-4892-83c3-dc8802562397

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
section
namespace QuantumChannel
open QuantumState
universe u
end QuantumChannel
namespace QuantumChannel
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]
end
end QuantumChannel
namespace QuantumChannel
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
private lemma nonneg_apply_eq_zero_of_inner_self_eq_zero_lm
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {A : L ℋ} (hA : 0 ≤ A) {x : ℋ}
    (h_inner : RCLike.re (inner ℂ (A x) x) = 0) :
    A x = 0 := by
  set s : L ℋ := CFC.sqrt A with hs_def
  have hs_nn : (0 : L ℋ) ≤ s := CFC.sqrt_nonneg A
  have hs_sq : s * s = A := CFC.sqrt_mul_sqrt_self A
  have hs_pos : s.IsPositive := (LinearMap.nonneg_iff_isPositive s).mp hs_nn
  have hs_sym : s.IsSymmetric := hs_pos.1
  have h_s_apply : s (s x) = A x := by
    have : (s * s) x = A x := by rw [hs_sq]
    exact this
  have h_norm_sq : ‖s x‖ ^ 2 = RCLike.re (inner ℂ (A x) x) := by
    have h1 : inner ℂ (s x) (s x) = inner ℂ (s (s x)) x := (hs_sym (s x) x).symm
    have h2 : inner ℂ (s (s x)) x = inner ℂ (A x) x := by rw [h_s_apply]
    have h3 : (inner ℂ (s x) (s x) : ℂ) = inner ℂ (A x) x := h1.trans h2
    rw [← @inner_self_eq_norm_sq ℂ ℋ, h3]
  rw [h_inner] at h_norm_sq
  have h_sx_norm : ‖s x‖ = 0 := by
    have h_pow : ‖s x‖ ^ 2 = 0 := h_norm_sq
    exact pow_eq_zero_iff two_ne_zero |>.mp h_pow
  have h_sx : s x = 0 := norm_eq_zero.mp h_sx_norm
  rw [← h_s_apply, h_sx, map_zero]
end
end QuantumChannel
namespace QuantumChannel
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
end
end QuantumChannel
namespace QuantumChannel
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
end
end QuantumChannel
namespace QuantumChannel
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
end
end QuantumChannel
namespace QuantumChannel
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]
end
end QuantumChannel
namespace QuantumChannel
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
end
end QuantumChannel
namespace QuantumChannel
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
end
end QuantumChannel
end

set_option autoImplicit true
open QuantumChannel
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
namespace QuantumChannel
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {A : L ℋ} (hA : 0 ≤ A) {x : ℋ}
    (h_inner : RCLike.re (inner ℂ (A x) x) = 0) :
    A x = 0 := by
  exact nonneg_apply_eq_zero_of_inner_self_eq_zero_lm hA h_inner
end QuantumChannel
