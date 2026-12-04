-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_Ldexb_toCols__eq_fromRows_11a1b62df516
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:00:06.52393+00:00
-- url     : https://prove2.me/submissions/88957eb1-7f63-42b2-97cc-e13299c25a8a

import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_LdExOfLeaves
import Definitions.hex_3f.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_InclusionFromRowsIdentityZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {Y : Spc F E n}
namespace PositivityTheory.SiegelWeilFormula.Ldexb
theorem _root_.solution {R m k : Type} (M : Matrix (m ⊕ m) (k ⊕ k) R) :
    M.toCols₁ = Matrix.fromRows M.toBlocks₁₁ M.toBlocks₂₁ := by
  ext (i | i) j <;> rfl
end PositivityTheory.SiegelWeilFormula.Ldexb
