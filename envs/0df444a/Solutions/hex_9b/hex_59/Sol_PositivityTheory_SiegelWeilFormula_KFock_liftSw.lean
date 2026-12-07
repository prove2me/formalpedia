-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KFock.liftSw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:36:07.883351+00:00
-- url     : https://prove2.me/submissions/3d344545-c4d1-41ba-a920-98a58d41920b

import Definitions.hex_35.hex_d9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_ProdGenMem
import Definitions.hex_83.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_LiftExOf
import Theorems.hex_58.hex_9e.Thm_PositivityTheory_SiegelWeilFormula_KFock_linLift
import Theorems.hex_5f.hex_18.Thm_PositivityTheory_SiegelWeilFormula_KFock_tens_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFock
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.KFock
theorem _root_.solution (hB : TBij) (d : SD σ) (R : RD d) (w : InfinitePlace F) (Ψ : Mx F E d.m d.n → ℂ) (hΨ : Ψ ∈ R.away w) :
    ∃ φ : 𝓢(Fin d.m → Fin d.n → ℂ, ℂ) →ₗ[ℂ] d.Fn, ∀ S, φ S ∈ d.sch ∧ d.T (φ S) = R.tens w S Ψ :=
  linLift hB d (tensS R w Ψ) fun S => tens_mem d R w S ⟨S, rfl⟩ Ψ hΨ
end PositivityTheory.SiegelWeilFormula.KFock
