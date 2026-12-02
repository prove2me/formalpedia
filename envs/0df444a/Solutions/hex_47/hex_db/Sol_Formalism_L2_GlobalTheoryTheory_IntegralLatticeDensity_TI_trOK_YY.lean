-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.TI.trOK_YY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:13:57.942612+00:00
-- url     : https://prove2.me/submissions/5619465e-6d21-4ed8-8530-000b6f0254cf

import Mathlib
import Definitions.hex_3e.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfArith
import Definitions.hex_af.hex_92.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrdUnimod
import Definitions.hex_e3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonicAevalEqZero
import Definitions.hex_b8.hex_ae.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfInt
import Theorems.hex_c2.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_sE_add_left
import Theorems.hex_48.hex_e3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_sE_add_right
import Theorems.hex_0e.hex_42.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_sE_zero_left
import Theorems.hex_6e.hex_63.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_sE_zero_right
import Theorems.hex_c2.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_sE_smul_left
import Theorems.hex_c7.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_sE_smul_right
import Theorems.hex_b1.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_sE_esmul_left
import Theorems.hex_65.hex_af.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_sE_esmul_right
import Theorems.hex_12.hex_3d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_sE_hom
import Theorems.hex_86.hex_25.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_trOK_zero
import Theorems.hex_41.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_trOK_add
import Theorems.hex_89.hex_9d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_trOK_mul
import Theorems.hex_e8.hex_94.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_trOK_gen
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.TI
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits Matrix
variable (D : D7)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.TI
theorem _root_.solution {N N' : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (hL : letI := D.host.cmStar; IsSDLat D.host.E N L)
    (hL' : letI := D.host.cmStar; IsSDLat D.host.E N' L')
    (A B : Matrix (Fin N') (Fin N) D.host.E) (hA : A ∈ YYl D L L') (hB : B ∈ YYl D L L') :
    TrOK D (sE D A B) := by

  have hgen : ∀ a ∈ (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E), ∀ A₀ ∈ homL D L L',
      ∀ b ∈ (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E), ∀ B₀ ∈ homL D L L',
      TrOK D (sE D (a • A₀) (b • B₀)) := by
    intro a ha A₀ hA₀ b hb B₀ hB₀
    rw [sE_esmul_left, sE_esmul_right, ← mul_assoc]
    exact trOK_gen D a b ha hb ⟨sE D A₀ B₀, sE_hom D L L' hL hL' A₀ B₀ hA₀ hB₀⟩
  have h1 : ∀ A ∈ YYl D L L', ∀ b ∈ (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E),
      ∀ B₀ ∈ homL D L L', TrOK D (sE D A (b • B₀)) := by
    intro A hA b hb B₀ hB₀
    induction hA using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨a, ha, A₀, hA₀, rfl⟩ := hA
      exact hgen a ha A₀ hA₀ b hb B₀ hB₀
    | zero => rw [sE_zero_left]; exact trOK_zero D
    | add A A' _ _ h2 h3 => rw [sE_add_left]; exact trOK_add D h2 h3
    | smul o A _ h2 => rw [sE_smul_left]; exact trOK_mul D h2 o
  induction hB using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨b, hb, B₀, hB₀, rfl⟩ := hB
    exact h1 A hA b hb B₀ hB₀
  | zero => rw [sE_zero_right]; exact trOK_zero D
  | add B B' _ _ h2 h3 => rw [sE_add_right]; exact trOK_add D h2 h3
  | smul o B _ h2 => rw [sE_smul_right]; exact trOK_mul D h2 (cO D o)
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.TI
