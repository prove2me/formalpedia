-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.exG_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:22:45.878004+00:00
-- url     : https://prove2.me/submissions/64ab6d66-ce70-42d0-a3c6-036434a80b76

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_d8.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_ExGModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix QuadraticAlgebra
namespace UpperTheory.V.Z.Sym.Glob
open Loc
variable {K : Type} [Field K] {Δ τ : K}
private theorem sg_mul (x y : EL Δ τ) : sigL (x * y) = sigL x * sigL y := by
  ext <;> simp [sigL] <;> ring
end UpperTheory.V.Z.Sym.Glob
end

set_option autoImplicit false
open Matrix QuadraticAlgebra
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open Loc
variable {K : Type} [Field K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution [CharZero K] {c : K} {d m : EL Δ τ} (h : IsDat c d m) :
    ∃ y : Lsq K Δ, algebraMap K (Lsq K Δ) (2 + τ) * QuadraticAlgebra.norm m = y * star y := by
  have h1 : star m = sigL m := by
    conv_lhs => rw [← h.m_star, star_star]
  have ho : ofE Δ (ω : Etau K τ) = ω := by ext <;> simp [ofE, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hd : d * sigL d = ω := h.d_norm.trans ho
  have hd' : star d * star (sigL d) = star ω := by rw [← star_mul', hd]
  have hn : (ω : EL Δ τ) * star ω = 1 := by rw [← algebraMap_norm_eq_mul_star]; simp [QuadraticAlgebra.norm_def]
  have ht : (ω : EL Δ τ) + star ω = algebraMap _ _ (algebraMap K (Lsq K Δ) τ) := by
    rw [← algebraMap_trace_eq_add_star, trace_omega]
  have hs : sigL (1 + star ω : EL Δ τ) = 1 + star ω := by
    ext <;> simp [sigL, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  set y : EL Δ τ := m * d * (1 + star ω) with hy
  have hys : star y = y := by
    rw [hy, star_mul', star_mul', h1, h.m_sig, star_add, star_one, star_star]
    linear_combination (m * d * (1 + ω)) * hd' + m * d * hn
  have him : y.im = 0 := by
    have e := congrArg QuadraticAlgebra.im hys
    rw [im_star] at e
    have e1 := congrArg QuadraticAlgebra.re e
    have e2 := congrArg QuadraticAlgebra.im e
    simp only [re_neg, im_neg] at e1 e2
    ext
    · exact self_eq_neg.1 e1.symm
    · exact self_eq_neg.1 e2.symm
  have hy1 : y = algebraMap _ _ y.re := by ext1 <;> simp [him]
  have hy2 : sigL y = algebraMap _ _ (star y.re) := by ext1 <;> simp [him, sigL]
  refine ⟨y.re, QuadraticAlgebra.algebraMap_injective (a := -1) (b := algebraMap K (Lsq K Δ) τ) ?_⟩
  rw [map_mul, map_mul, ← hy1, ← hy2, algebraMap_norm_eq_mul_star, hy, sg_mul, sg_mul, hs, ← h1, map_add, map_add, ← ht,
    map_ofNat, map_ofNat]
  linear_combination (-(m * star m * (1 + star ω) ^ 2)) * hd - (m * star m * (2 + star ω)) * hn
end UpperTheory.V.Z.Sym.Glob
