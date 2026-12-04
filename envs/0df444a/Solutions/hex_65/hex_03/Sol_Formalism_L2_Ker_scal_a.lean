-- Prove2me | solution 1 for Formalism.L2.Ker.scal_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:40:59.361881+00:00
-- url     : https://prove2.me/submissions/bb4ece9f-7f00-4e6f-abaa-e9a4528c8950

import Mathlib
import Definitions.hex_11.hex_75.Def_Formalism_LocalToGlobal_KernelLattices_ThEquiv
import Definitions.hex_b0.hex_cf.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_AtZeroCompProdX
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_b9.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPOf
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} (A : Amb X) {a b : ℕ} (Sall SB : Finset (HeightOneSpectrum (𝓞 X.E))) (D : ℕ)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ) (mI : SB → X.E → X.K)
  (lam : X.Tau → DomWeight a) (lam' : X.Tau → DomWeight b) (n : X.Tau → ℕ)
namespace Formalism.L2.Ker
theorem _root_.solution {ι K : Type} [Fintype ι] [Field K] (d : ι → K) (hd : ∀ τ, d τ ≠ 0) (e s : ι → ℤ) (n : ι → ℕ) (B : ℕ)
    (hw : ∀ τ, (n τ : ℤ) + (B : ℤ) - e τ = s τ) :
    (∏ τ, d τ ^ (-(e τ))) * (∏ τ, d τ) ^ (B : ℤ) * ∏ τ, d τ ^ n τ = ∏ τ, (d τ)⁻¹ ^ (-(s τ)) := by
  rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [← zpow_natCast (d τ) (n τ), ← zpow_add₀ (hd τ), ← zpow_add₀ (hd τ), inv_zpow', neg_neg]
  congr 1
  have := hw τ
  omega
end Formalism.L2.Ker
