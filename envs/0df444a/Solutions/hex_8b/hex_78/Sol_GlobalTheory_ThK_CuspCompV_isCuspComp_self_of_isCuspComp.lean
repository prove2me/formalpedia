-- Prove2me | solution 1 for GlobalTheory.ThK.CuspCompV.isCuspComp_self_of_isCuspComp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:57:20.309492+00:00
-- url     : https://prove2.me/submissions/f1c7d4f7-abb9-4a8e-b366-911022dc5259

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_79.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameThetaIntegralBoundStatement
import Definitions.hex_e2.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataWittFrameScaled
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_58.hex_d7.Thm_GlobalTheory_StdPar_IsAutOn_isConstAlong_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CuspCompV
open GlobalTheory.StdPar
namespace GlobalTheory.ThK.CuspCompV
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
    {S : Finset (Fin r)} {K : Subgroup (GAd σ J)} {φ φc : GAd σ J → ℂ} (h : IsCuspComp σ J X Y S K φ φc) :
    IsCuspComp σ J X Y S K φc φc := by
  obtain ⟨h1, _, _, hint⟩ := h
  exact ⟨h1, φc, h1.1.isConstAlong_self, fun ψ hψ μ 𝓕 a b g g' =>
    ⟨(hint ψ hψ μ 𝓕 a b g g').2.1, (hint ψ hψ μ 𝓕 a b g g').2.1, rfl⟩⟩
end GlobalTheory.ThK.CuspCompV
