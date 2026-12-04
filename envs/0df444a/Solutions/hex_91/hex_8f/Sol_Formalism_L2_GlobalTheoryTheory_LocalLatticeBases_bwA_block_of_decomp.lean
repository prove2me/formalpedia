-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_block_of_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:59:29.977148+00:00
-- url     : https://prove2.me/submissions/fb3638f4-7259-49ce-9893-c14d4fddf25f

import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Theorems.hex_93.hex_f4.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_natW_anti
import Theorems.hex_86.hex_95.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_span_sandwich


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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tt : FormsTied D u) (h : BwDecomp D u Tt) : BwBlock D u Tt := by
  intro w hw hs v hv i hi c B B' hB hB' g hg
  obtain ⟨K₁, K₂, j, p, x, h₁, h₂, hpO, hp, hxO, hN, hc⟩ := h w hw hs v hv i hi c B B' hB hB'
  rw [hc, hN, mul_smul]
  have hg' : MvPolynomial.map (Int.castRingHom ℂ) g ∈
      bwA_span (bwA_Ow D w) le_rfl ((D.fm u).lam i ((D.fm u).tauOf w v)).natW :=
    Submodule.subset_span ⟨g, hg, rfl⟩
  have := bwA_span_sandwich (bwA_Ow D w) le_rfl _ (bwA_natW_anti _) (D.R.N_pos i) j p hpO hp K₁ K₂ h₁ h₂ _ hg'
  have e : x • (p ^ ((D.fm u).lam i ((D.fm u).tauOf w v)).natW ⟨0, D.R.N_pos i⟩ •
      Formalism.GradedWeylDivisibility.rowAct ℂ (K₁ * Matrix.diagonal (Function.update 1 j p⁻¹) * K₂) (MvPolynomial.map (Int.castRingHom ℂ) g)) =
      (⟨x, hxO⟩ : bwA_Ow D w) • (p ^ ((D.fm u).lam i ((D.fm u).tauOf w v)).natW ⟨0, D.R.N_pos i⟩ •
      Formalism.GradedWeylDivisibility.rowAct ℂ (K₁ * Matrix.diagonal (Function.update 1 j p⁻¹) * K₂) (MvPolynomial.map (Int.castRingHom ℂ) g)) := rfl
  rw [e]
  exact Submodule.smul_mem _ _ this
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
