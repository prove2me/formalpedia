-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TateRes.setLIntegral_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:25:13.146997+00:00
-- url     : https://prove2.me/submissions/a2ac1ddf-990f-4333-ac1b-a52b70d29eef

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_17.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global GroundTheory.Global.IdeleGroup PositivityTheory.Rg.Base1
open scoped ENNReal NNReal NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateRes
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.TateRes
theorem _root_.solution (g : normOneSubgroup F → ℝ≥0∞)
    (hg : ∀ (ξ : Fˣ) u, g (diagonalToNormOne F ξ * u) = g u) (b : normOneSubgroup F) :
    ∫⁻ u in normOneFundamentalDomain F, g (u * b) ∂normOneMeasure F =
      ∫⁻ u in normOneFundamentalDomain F, g u ∂normOneMeasure F := by
  have hD := isFundamentalDomain_normOneFundamentalDomain F (normOneMeasure F)
  have hD' := hD.smul_of_comm b
  have hinv : ∀ (γ : (diagonalNormOne F).op) (x : normOneSubgroup F), g (γ • x) = g x := by
    rintro ⟨γ, hγ⟩ x
    obtain ⟨k, hk⟩ := Subgroup.mem_op.1 hγ
    have e : γ.unop = diagonalToNormOne F k := Subtype.ext hk.symm
    change g (x * γ.unop) = g x
    rw [e, mul_comm]
    exact hg k x
  rw [hD.setLIntegral_eq hD' g hinv]
  have := (measurePreserving_mul_left (normOneMeasure F) b).setLIntegral_comp_emb
    (MeasurableEquiv.mulLeft b).measurableEmbedding g (normOneFundamentalDomain F)
  simp_rw [mul_comm _ b]
  exact this
end GlobalTheory.CompanionTheory.TateRes
