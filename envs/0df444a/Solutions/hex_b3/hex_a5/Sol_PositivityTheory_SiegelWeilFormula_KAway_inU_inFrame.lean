-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KAway.inU_inFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:01:06.980202+00:00
-- url     : https://prove2.me/submissions/39d9cce7-c48e-4d83-9ed2-a90b25bce454

import Definitions.hex_b0.hex_fd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdDecomp
import Definitions.hex_06.hex_00.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_DecAlg
import Definitions.hex_72.hex_6d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_MatrixOfUnipotentFrame
import Definitions.hex_dd.hex_1a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_IsUnitDetInFrame
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c1.hex_0c.Thm_PositivityTheory_SiegelWeilFormula_kunf_frame_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KAway
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (d : PositivityTheory.SiegelWeilFormula.SD σ)
variable {d} {ε : ℤˣ} (hε : d.b.1ᵀ * dbl d.Y.J * d.b.1.map σ = fromBlocks 0 1 (((ε : ℤ) : E) • 1) 0)
include hε
namespace PositivityTheory.SiegelWeilFormula.KAway
theorem _root_.solution (x : d.G) : (inFrame d.b x)ᵀ * jF d.n ε * (inFrame d.b x).map (cA σ) = jF d.n ε :=
  PositivityTheory.SiegelWeilFormula.kunf.frame_eq hε x
end PositivityTheory.SiegelWeilFormula.KAway
