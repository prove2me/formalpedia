-- Prove2me | solution 2 for GlobalTheory.LeviIdx.adelicGL_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:47:38.837185+00:00
-- url     : https://prove2.me/submissions/c37070ac-e222-4ec5-8233-f90f1d1a47f8

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_c1.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroZero
import Theorems.hex_9d.hex_44.Thm_GlobalTheory_LeviIdx_lift_unitary
import Theorems.hex_f6.hex_6f.Thm_GlobalTheory_LeviIdx_locM_unitary
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped Matrix
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.LeviIdx
open GlobalTheory.EmbChart
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {v : HeightOneSpectrum (𝓞 F)} {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.LeviIdx
theorem _root_.solution (h : IsCMExt F E σ) (t : E →ₐ[F] Fv F v) (K : Matrix ι ι E)
    (hK : IsUnit (K.map t).det) (skew : ∀ i j, σ (K j i) = -K i j) (g : GL ι (Fv F v)) :
    ((adelicGL h t K hK g : GL ι (AE F E)) : Matrix ι ι (AE F E))ᵀ * incM F K *
      ((adelicGL h t K hK g : GL ι (AE F E)) : Matrix ι ι (AE F E)).map (cA σ) = incM F K :=
  lift_unitary v σ K _ (locM_unitary h t K hK skew g)
end GlobalTheory.LeviIdx
