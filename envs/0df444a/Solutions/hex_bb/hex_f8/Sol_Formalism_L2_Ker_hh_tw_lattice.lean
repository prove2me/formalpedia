-- Prove2me | solution 1 for Formalism.L2.Ker.hh_tw_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:15:38.637932+00:00
-- url     : https://prove2.me/submissions/218ca899-eec4-46c9-bed9-56fcc92a615e

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_f7.hex_2d.Thm_Formalism_L2_Ker_hh_tw_of
import Theorems.hex_89.hex_99.Thm_Formalism_L2_Ker_hh_of_tw
import Theorems.hex_3e.hex_98.Thm_Formalism_L2_Ker_fg_of_scale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace Formalism.L2.Ker
theorem _root_.solution {n : ℕ} (N' : Submodule (𝓞 E) (Sp E n)) (hL : Submodule.IsLattice E N') {c : ℕ} (hc : 0 < c)
    (e : HeightOneSpectrum (𝓞 E) → ℤ) (he : ∀ Q, e Q = 1 ∨ e Q = 0 ∨ e Q = -1) : Submodule.IsLattice E (twist₂ N' c e) := by
  have hc0 : (c : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hcE : (c : E) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  refine ⟨fg_of_scale _ _ hL.fg (c : 𝓞 E) hc0 fun x hx => hh_of_tw N' hc e he hx, ?_⟩
  rw [eq_top_iff, ← hL.span_eq_top]
  apply Submodule.span_le.2
  intro y hy
  have h1 : (c : 𝓞 E) • y ∈ twist₂ N' c e := hh_tw_of N' hc e he hy
  have h2 : (c : E)⁻¹ • ((c : 𝓞 E) • y) = y := by
    rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul E, smul_smul, inv_mul_cancel₀ hcE, one_smul]
  rw [SetLike.mem_coe, ← h2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
end Formalism.L2.Ker
