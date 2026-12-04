-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.local_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T19:06:48.491596+00:00
-- url     : https://prove2.me/submissions/2678f3ba-6b21-487d-b4d4-2cf64778fdc9

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_57.hex_99.Thm_Formalism_L2_KerInert_WAP_locInt_int
import Theorems.hex_01.hex_ed.Thm_Formalism_L2_KerInert_WAP_locInt_mul
import Theorems.hex_47.hex_00.Thm_Formalism_L2_KerInert_WAP_locInt_of_tens
import Theorems.hex_4d.hex_12.Thm_Formalism_L2_KerInert_WAP_mloc_mul
import Theorems.hex_84.hex_6a.Thm_Formalism_L2_KerInert_WAP_mloc_star
import Theorems.hex_34.hex_d1.Thm_Formalism_L2_KerInert_WAP_mloc_sub
import Theorems.hex_1e.hex_33.Thm_Formalism_L2_KerInert_WAP_mloc_one
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct Matrix
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.WAP
namespace Formalism.L2.KerInert.WAP
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
    (v : HeightOneSpectrum (𝓞 (fixF E))) (θ : 𝓞 E) (hδ : (θ : E) - star (θ : E) ≠ 0) (c : ℤ) (hc0 : c ≠ 0)
    (hcδ : ∃ a : 𝓞 E, algebraMap (𝓞 E) E a = (c : E) * ((θ : E) - star (θ : E))⁻¹)
    (G : Matrix (Fin n) (Fin n) E) (hG : G ∈ Matrix.unitaryGroup (Fin n) E)
    (hcG : ∀ i j, ∃ a : 𝓞 E, algebraMap (𝓞 E) E a = (c : E) * G i j)
    (γ : Matrix (Fin n) (Fin n) E)
    (hcong : ∀ i j, ∃ s ∈ PI.UnitaryApproxDefs.tensInt (F := fixF E) (v.adicCompletion (fixF E))
        (PI.UnitaryApproxDefs.intOE E) (v.adicCompletionIntegers (fixF E)).toSubring,
        PI.UnitaryApproxDefs.inclE (F := fixF E) (v.adicCompletion (fixF E)) (G i j) -
          PI.UnitaryApproxDefs.inclE (F := fixF E) (v.adicCompletion (fixF E)) (γ i j) =
        PI.UnitaryApproxDefs.inclE (F := fixF E) (v.adicCompletion (fixF E)) ((c * c : ℤ) : E) * s) :
    MLoc v (star G * γ) ∧ MLoc v (star γ * G) := by
  have hc' : (c : E) ≠ 0 := Int.cast_ne_zero.mpr hc0
  have hcc : ((c * c : ℤ) : E) ≠ 0 := by
    push_cast
    exact mul_ne_zero hc' hc'
  let Y : Matrix (Fin n) (Fin n) E := fun i j => (c : E) * ((G i j - γ i j) / ((c * c : ℤ) : E))
  have hY : MLoc v Y := by
    intro i j
    obtain ⟨s, hs, hsx⟩ := hcong i j
    have hx : PI.UnitaryApproxDefs.inclE (F := fixF E) (v.adicCompletion (fixF E))
        ((G i j - γ i j) / ((c * c : ℤ) : E)) ∈ PI.UnitaryApproxDefs.tensInt (F := fixF E) (v.adicCompletion (fixF E))
          (PI.UnitaryApproxDefs.intOE E) (v.adicCompletionIntegers (fixF E)).toSubring := by
      have e : PI.UnitaryApproxDefs.inclE (F := fixF E) (v.adicCompletion (fixF E))
          ((G i j - γ i j) / ((c * c : ℤ) : E)) = s := by
        rw [div_eq_mul_inv, map_mul, map_sub, hsx, mul_comm _ s, mul_assoc, ← map_mul, mul_inv_cancel₀ hcc,
          map_one, mul_one]
      rw [e]
      exact hs
    have h1 := locInt_of_tens (v := v) θ hx
    obtain ⟨a, ha⟩ := hcδ
    have h2 : LocInt v ((c : E) * ((θ : E) - star (θ : E))⁻¹) := by
      rw [← ha]
      exact locInt_int a
    have e : Y i j = ((c : E) * ((θ : E) - star (θ : E))⁻¹) *
        (((θ : E) - star (θ : E)) * ((G i j - γ i j) / ((c * c : ℤ) : E))) := by
      show (c : E) * _ = _
      field_simp
    rw [e]
    exact locInt_mul h2 h1
  have hGi : MLoc v ((c : E) • G) := fun i j => by
    obtain ⟨a, ha⟩ := hcG i j
    rw [Matrix.smul_apply, smul_eq_mul, ← ha]
    exact locInt_int a
  have hγe : γ = G - (c : E) • Y := by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    show γ i j = G i j - (c : E) * ((c : E) * ((G i j - γ i j) / ((c * c : ℤ) : E)))
    push_cast
    field_simp
    ring
  have hsc : star ((c : E) • G) = (c : E) • star G := by rw [star_smul, star_intCast]
  have hGG : star G * G = 1 := Matrix.mem_unitaryGroup_iff'.mp hG
  have hA : star G * γ = 1 - star ((c : E) • G) * Y := by
    rw [hγe, Matrix.mul_sub, hGG, hsc, Matrix.mul_smul, Matrix.smul_mul]
  have hB : star γ * G = 1 - star Y * ((c : E) • G) := by
    rw [hγe, star_sub, Matrix.sub_mul, hGG, star_smul, star_intCast, Matrix.smul_mul, Matrix.mul_smul]
  refine ⟨?_, ?_⟩
  · rw [hA]
    exact mloc_sub mloc_one (mloc_mul (mloc_star hGi) hY)
  · rw [hB]
    exact mloc_sub mloc_one (mloc_mul (mloc_star hY) hGi)
end Formalism.L2.KerInert.WAP
