-- Prove2me | solution 1 for GlobalTheory.NormOneUnit.inf_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:00:46.74423+00:00
-- url     : https://prove2.me/submissions/5d6b6496-8825-44dd-bc60-5a3e9818a0f5

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_CharVal_valuation_conjP
import Theorems.hex_b1.hex_e0.Thm_P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651
import Theorems.hex_ac.hex_08.Thm_P2M_GlobalTheory_CharVal_conjP_conjP__30e8d6e9d4f6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
open GlobalTheory GlobalTheory.NormOneUnit
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv ReciprocityTheory.Neutral.Bridge.HCFR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {K : Type} [Field K] {σ : K →+* ℂ} {μ : Chr F E K} {ξ : HChar E}
namespace GlobalTheory.NormOneUnit
theorem _root_.solution (h : Reads σ μ ξ) (x : Eˣ) : ξ.inf x = 1 := by
  have h1 : ∀ (w : InfinitePlace E) (y : (w.Completion)ˣ), finAf F E (infIdele E w y) = 1 := by
    intro w y
    apply Units.ext
    apply (afIso F E).injective
    rw [afIso_finAf, Units.val_one, map_one]
    rfl
  have hfin : finAf F E (Formalism.L2.Host.infDiag x) = 1 := by
    rw [Formalism.L2.Host.infDiag, MonoidHom.finsetProd_apply, map_prod]
    exact Finset.prod_eq_one fun w _ => h1 w _
  apply Units.ext
  have := h (Formalism.L2.Host.infDiag x)
  rw [hfin, map_one, Units.val_one, map_one] at this
  exact this
end GlobalTheory.NormOneUnit
