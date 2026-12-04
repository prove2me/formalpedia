-- Prove2me | solution 1 for Formalism.L2.KerInert.RepFrame.span_top_of_locBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:29:49.342395+00:00
-- url     : https://prove2.me/submissions/6963200f-b82b-4e1f-a309-255259403e38

import Definitions.hex_32.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepFrame
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_4c.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepTrace
import Theorems.hex_84.hex_4a.Thm_Formalism_L2_KerInert_RepFrame_exists_nat_integral
import Theorems.hex_20.hex_34.Thm_Formalism_L2_KerInert_RepFrame_mem_span_of_locBasis
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_73.hex_29.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_YY_lower
import Theorems.hex_83.hex_18.Thm_PI_KLW_Unimod_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrame
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
variable (D : D7)
variable {D}
namespace Formalism.L2.KerInert.RepFrame
theorem _root_.solution {p : ℕ} [Fact p.Prime] {N N' r : ℕ}
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (hL : letI := D.host.cmStar; IsSDLat D.host.E N L) (hL' : letI := D.host.cmStar; IsSDLat D.host.E N' L')
    {b : Fin r → Matrix (Fin N') (Fin N) D.host.E} (hb : LocBasis D p (YYl D L L') b) :
    ⊤ ≤ Submodule.span D.host.K (Set.range b) := by
  obtain ⟨M, hM, hlow⟩ := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL.YY_lower D L L' hL hL'
  intro B _
  obtain ⟨n, hn, hnB⟩ := exists_nat_integral D B
  have hA : ∀ i j, IsIntegral ℤ (((n : D.host.E) • B) i j) := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]; exact hnB i j
  have h1 := mem_span_of_locBasis hb (hlow _ hA)
  rw [Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul D.host.K,
    ← Int.cast_smul_eq_zsmul D.host.K, smul_smul] at h1
  have hMn : ((M : D.host.K) * (n : D.host.K)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hM) (by exact_mod_cast hn.ne')
  have h2 := Submodule.smul_mem _ ((M : D.host.K) * (n : D.host.K))⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hMn, one_smul] at h2
end Formalism.L2.KerInert.RepFrame
