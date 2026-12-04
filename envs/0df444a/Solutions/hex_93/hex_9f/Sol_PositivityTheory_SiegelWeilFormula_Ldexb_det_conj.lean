-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ldexb.det_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:07:14.944334+00:00
-- url     : https://prove2.me/submissions/a35719b8-1c33-44ba-880d-8c007de0c7f7

import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_LdExOfLeaves
import Definitions.hex_3f.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_InclusionFromRowsIdentityZero
import Theorems.hex_70.hex_85.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ldexb_incM_mul_inv__99c5facd830b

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
omit [NumberField E]
namespace PositivityTheory.SiegelWeilFormula.Ldexb
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (t₀ : GL ι E) (S : Matrix ι ι (AE F E)) :
    (incM F (t₀⁻¹).1 * S * incM F t₀.1).det = S.det := by
  calc (incM F (t₀⁻¹).1 * S * incM F t₀.1).det = S.det * (incM F t₀.1 * incM F (t₀⁻¹).1).det := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]; ring
    _ = S.det := by rw [incM_mul_inv', Matrix.det_one, mul_one]
end PositivityTheory.SiegelWeilFormula.Ldexb
