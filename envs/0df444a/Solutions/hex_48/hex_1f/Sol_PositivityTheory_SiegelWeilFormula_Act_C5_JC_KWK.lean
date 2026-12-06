-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C5.JC.KWK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:00:23.920826+00:00
-- url     : https://prove2.me/submissions/fe7555c1-71e8-4e16-a5d9-ef226a995c53

import Definitions.hex_80.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ProjectedBlockUpperSum
import Definitions.hex_ef.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_HomExtensionByZeroOrthDecompRational
import Theorems.hex_44.hex_99.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_JW
import Theorems.hex_65.hex_e5.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_Kmul
import Theorems.hex_0f.hex_08.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_K_law
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_42.hex_68.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_NQ_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.JC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}
variable {L : LD d}
variable {R : RD d}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}
namespace PositivityTheory.SiegelWeilFormula.Act.C5.JC
theorem _root_.solution (R : RD d) (L : LD d) (γ' : G2 σ L.Y) :
    inFrame d.b (L.j γ')⁻¹ * W R * ((inFrame d.b (L.j γ')⁻¹).map (cA σ))ᵀ = W R := by
  rw [Matrix.mul_assoc, ← JW (Kmul L γ') (K_law R L γ'), ← Matrix.mul_assoc, Kmul, Matrix.one_mul]
end PositivityTheory.SiegelWeilFormula.Act.C5.JC
