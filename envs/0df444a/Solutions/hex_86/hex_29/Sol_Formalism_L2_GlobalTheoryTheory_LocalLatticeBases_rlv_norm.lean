-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:17:12.37705+00:00
-- url     : https://prove2.me/submissions/c9273762-01e3-4d9e-be24-3ebc740e9eb6

import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a1.hex_08.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_forms_involution_eq_host_conj
import Theorems.hex_0c.hex_ad.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_host_conj_involutive
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (A : AtTTied u) (v : (D.mem u).A.vT) (a : 𝓞 D.host.E) (ha : a ∉ A.Pv v) (hq : a ∉ rlvQ A v) :
    ∃ r : 𝓞 D.host.F, r ∉ (A.eV v).1.asIdeal ∧ ∃ b : 𝓞 D.host.E, algebraMap (𝓞 D.host.F) (𝓞 D.host.E) r = b * a := by
  obtain ⟨b, hb⟩ : ∃ b : 𝓞 D.host.E, b = RingOfIntegers.mapRingHom (sigD D : D.host.E →+* D.host.E) a := ⟨_, rfl⟩
  have hbE : (b : D.host.E) = sigD D (a : D.host.E) := by rw [hb]; rfl
  have hσσ : ∀ x, sigD D (sigD D x) = x := fun x => by rw [forms_involution_eq_host_conj, forms_involution_eq_host_conj, host_conj_involutive]
  have hfix : ((b : D.host.E) * (a : D.host.E)) ∈ (algebraMap D.host.F D.host.E).range := by
    let _ := D.host.cmStar
    rw [← D.sp.cm.fixed]
    show sigD D ((b : D.host.E) * (a : D.host.E)) = (b : D.host.E) * (a : D.host.E)
    rw [map_mul, hbE, hσσ, mul_comm]
  obtain ⟨r0, hr0⟩ := hfix
  have hr0i : IsIntegral ℤ r0 := by
    have h1 : IsIntegral ℤ (algebraMap D.host.F D.host.E r0) := by
      rw [hr0]
      exact RingOfIntegers.isIntegral_coe (b * a)
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ D.host.F D.host.E)
      (algebraMap D.host.F D.host.E).injective).1 h1
  obtain ⟨r, hrr⟩ : ∃ r : 𝓞 D.host.F, (r : D.host.F) = r0 := ⟨⟨r0, hr0i⟩, rfl⟩
  have hr : algebraMap (𝓞 D.host.F) (𝓞 D.host.E) r = b * a := by
    apply RingOfIntegers.ext
    show algebraMap D.host.F D.host.E (r : D.host.F) = (b : D.host.E) * (a : D.host.E)
    rw [hrr, hr0]
  refine ⟨r, ?_, b, hr⟩
  have ha' : A.res v a ≠ 0 := fun h => ha (RingHom.mem_ker.2 h)
  have hb' : A.res v b ≠ 0 := by
    intro h
    apply hq
    show RingOfIntegers.mapRingHom (sigD D : D.host.E →+* D.host.E) a ∈ A.Pv v
    rw [← hb]
    exact RingHom.mem_ker.2 h
  rw [A.res_v v, hr, map_mul]
  exact mul_ne_zero hb' ha'
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
