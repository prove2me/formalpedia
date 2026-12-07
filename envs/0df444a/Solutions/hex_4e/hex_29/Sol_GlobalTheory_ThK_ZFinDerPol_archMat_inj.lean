-- Prove2me | solution 1 for GlobalTheory.ThK.ZFinDerPol.archMat_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:45.072005+00:00
-- url     : https://prove2.me/submissions/1929549d-ba18-4273-a65a-1810a8db5691

import Mathlib
import Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
import Definitions.hex_75.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLieDerivativePolynomialFockSeesawStatement
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_a1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRealLineDerivative
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_43.hex_4e.Thm_GlobalTheory_Orb_archMat_eq_archEquiv
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.FiniteLevelDerivatives
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ZFinDerPol
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.ZFinDerPol
theorem _root_.solution (hcm : IsCMExt F E σ) {m : ℕ} (J : Matrix (Fin m) (Fin m) E) {w : InfinitePlace F}
    (τ : EmbOver E w) {g g' : GArch σ J w} (h : GlobalTheory.Orb.archMat σ J τ g = GlobalTheory.Orb.archMat σ J τ g') : g = g' := by
  apply (archEquiv J hcm τ).injective
  rw [GlobalTheory.Orb.archMat_eq_archEquiv J hcm, GlobalTheory.Orb.archMat_eq_archEquiv J hcm] at h
  exact Subtype.ext (Units.ext h)
end GlobalTheory.ThK.ZFinDerPol
