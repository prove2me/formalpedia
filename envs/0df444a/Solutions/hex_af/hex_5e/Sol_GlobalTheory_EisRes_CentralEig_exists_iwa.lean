-- Prove2me | solution 1 for GlobalTheory.EisRes.CentralEig.exists_iwa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:39:58.879003+00:00
-- url     : https://prove2.me/submissions/d4635282-cff4-4353-9d2c-c0632c2395cc

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
import Definitions.hex_24.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinResidueHolomorphicRegion
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_4c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSettingHeightContinuous
import Definitions.hex_78.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightFunctionCompactRightTranslate
import Definitions.hex_4c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeApproximationUpwardIdele
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineContinuous
import Definitions.hex_2e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionSmooth
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_82.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinResidueHolomorphicRegionTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisRes GlobalTheory.EisRes.CentralEig
open GlobalTheory.UAut GlobalTheory.WeakHolFamily
open scoped ContDiff
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
variable {x : Matrix (Fin n) (Fin 1) E} {L : Submodule (𝓞 E) (Fin n → E)} {a : GL (Fin n) (AF F ⊗[F] E)}
  {h : GAd σ J → ℝ}
variable (hI : IsIwaHtG σ J x L a h)
include hI
namespace GlobalTheory.EisRes.CentralEig
theorem _root_.solution (g : GAd σ J) : ∃ p : adLineStab σ J x, ∃ k ∈ levelAll σ J L a, g = p * k :=
  let ⟨p, l, hp, k, hk, e⟩ := hI.1 g
  ⟨⟨p, l, hp⟩, k, hk, e⟩
end GlobalTheory.EisRes.CentralEig
