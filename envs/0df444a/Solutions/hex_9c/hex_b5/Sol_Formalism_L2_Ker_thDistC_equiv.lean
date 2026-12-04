-- Prove2me | solution 1 for Formalism.L2.Ker.thDistC_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:29:00.817294+00:00
-- url     : https://prove2.me/submissions/fc94013b-22ab-4799-8d97-65558e51b100

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_69.hex_32.Thm_Formalism_L2_Ker_divLat_gmap_iff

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
variable {X : Fields} (A : Amb X) {a b : ℕ} (Sall SB : Finset (HeightOneSpectrum (𝓞 X.E)))
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ) (mI : SB → X.E → X.K)
  (lam : X.Tau → DomWeight a) (lam' : X.Tau → DomWeight b) (n : X.Tau → ℕ)
variable (D : ℕ)
namespace Formalism.L2.Ker
theorem _root_.solution (hD : 0 < D) (rho : UF X.E a →* Module.End X.K (DIV.VV X.K lam)) (rho' : UF X.E b →* Module.End X.K (DIV.VV X.K lam'))
    (heq : ThEquivP (thDistC A Sall SB D sel mU mI lam lam' n) Sall D rho rho')
    (γ : UF X.E a) (γ' : UF X.E b) (N : Submodule (𝓞 X.E) (Sp X.E a)) (fr : Frs X.E a SB) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (fr' : Frs X.E b SB)
    (c : ℕ) (x : HomE X.E a b) (hN : IsSdLat N) (hN' : IsSdLat N') :
    thDistC A Sall SB D sel mU mI lam lam' n (gmap γ.1 N) (fun P => γ.1 * fr P) (gmap γ'.1 N') (fun P => γ'.1 * fr' P) c
        (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) =
      (rho' γ') ∘ₗ (thDistC A Sall SB D sel mU mI lam lam' n N fr N' fr' c x) ∘ₗ (rho γ⁻¹) := by
  by_cases hR : c ∣ D ∧ x ∈ divLat D (homAt Sall N N')
  · exact heq γ γ' N fr N' fr' c x ⟨hN, hN', Nat.pos_of_dvd_of_pos hR.1 hD, hR.1, hR.2⟩
  · have hR' : ¬ (c ∣ D ∧ (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) ∈ divLat D (homAt Sall (gmap γ.1 N) (gmap γ'.1 N'))) := by
      rw [divLat_gmap_iff]; exact hR
    unfold thDistC
    rw [if_neg hR, if_neg hR', LinearMap.zero_comp, LinearMap.comp_zero]
end Formalism.L2.Ker
