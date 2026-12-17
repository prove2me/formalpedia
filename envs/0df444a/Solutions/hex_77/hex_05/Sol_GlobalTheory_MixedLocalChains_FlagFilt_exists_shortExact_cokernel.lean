-- Prove2me | solution 1 for GlobalTheory.MixedLocalChains.FlagFilt.exists_shortExact_cokernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:45:57.280315+00:00
-- url     : https://prove2.me/submissions/3dc2d537-8388-40ad-8906-bef277926bbb

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationMapMono
import Definitions.hex_f3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationFlagFiltrationExists
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Theta_PhiYupTied_kernel
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory GlobalTheory.MixedLocalChains GlobalTheory.MixedLocalChains.FlagFilt
open GlobalTheory.VB TopologicalSpace
namespace GlobalTheory.MixedLocalChains.FlagFilt
theorem _root_.solution {C : Type*} [Category C] [Abelian C] {L₁ L₂ : ShortComplex C}
    (h₁ : L₁.ShortExact) (h₂ : L₂.ShortExact) (v : L₁ ⟶ L₂) [Mono v.τ₃] :
    ∃ S : ShortComplex C, S.ShortExact ∧ Nonempty (S.X₁ ≅ cokernel v.τ₁) ∧
      Nonempty (S.X₂ ≅ cokernel v.τ₂) ∧ Nonempty (S.X₃ ≅ cokernel v.τ₃) := by
  haveI := h₁.epi_g
  haveI := h₂.mono_f
  haveI := h₂.epi_g
  let D : ShortComplex.SnakeInput C :=
    { L₀ := kernel v, L₁ := L₁, L₂ := L₂, L₃ := cokernel v
      v₀₁ := kernel.ι v, v₁₂ := v, v₂₃ := cokernel.π v
      h₀ := kernelIsKernel v
      h₃ := cokernelIsCokernel v
      L₁_exact := h₁.exact, epi_L₁_g := inferInstance
      L₂_exact := h₂.exact, mono_L₂_f := inferInstance }
  have hz : IsZero D.L₀.X₃ := by
    have h0 : D.v₀₁.τ₃ = 0 := by
      rw [← cancel_mono v.τ₃, zero_comp]
      exact D.w₀₂_τ₃
    haveI := D.mono_v₀₁_τ₃
    exact IsZero.of_mono_eq_zero _ h0
  have hm : Mono D.L₃.f := D.L₂'_exact.mono_g (hz.eq_of_src _ _)
  haveI : Epi D.L₂.g := h₂.epi_g
  have he : Epi D.L₃.g := @ShortComplex.SnakeInput.epi_L₃_g _ _ _ D h₂.epi_g
  refine ⟨D.L₃, { exact := D.L₃_exact, mono_f := hm, epi_g := he }, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact IsColimit.coconePointUniqueUpToIso D.h₃τ₁ (colimit.isColimit _)
  · exact IsColimit.coconePointUniqueUpToIso D.h₃τ₂ (colimit.isColimit _)
  · exact IsColimit.coconePointUniqueUpToIso D.h₃τ₃ (colimit.isColimit _)
end GlobalTheory.MixedLocalChains.FlagFilt
