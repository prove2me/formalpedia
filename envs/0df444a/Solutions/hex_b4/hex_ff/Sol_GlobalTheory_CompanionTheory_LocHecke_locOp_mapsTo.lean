-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocHecke.locOp_mapsTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:47:35.953168+00:00
-- url     : https://prove2.me/submissions/d9fd65f4-1333-42c3-b07c-0fea63b4e111

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_d5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedTraceIndicatorLevelLocalUnitary
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_63.hex_4b.Thm_GlobalTheory_TwTrLin_finite_out_support
import Theorems.hex_78.hex_26.Thm_GlobalTheory_TwTrLin_levOp_mapsTo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.TwTrLin PositivityTheory.Rg.BcB.F.Eig
open scoped Classical Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {w : Pl E}
namespace GlobalTheory.CompanionTheory.LocHecke
theorem _root_.solution (σ : SmIrr (UL n w)) {K' : Subgroup (UL n w)} (ho : IsOpen (K' : Set (UL n w))) {f : UL n w → ℂ}
    (hf : IsHecke K' f) : ∀ v ∈ fixed σ.ρ K', levOp σ.ρ (KL n w) K' f LinearMap.id v ∈ fixed σ.ρ K' :=
  GlobalTheory.TwTrLin.levOp_mapsTo σ.ρ (KL n w) K' LinearMap.id f (GlobalTheory.TwTrLin.finite_out_support ho hf.1)
    (fun k hk x => (hf.2 k hk x).1) (fun k hk x => (hf.2 k hk x).2) (fun _ hv => hv)
end GlobalTheory.CompanionTheory.LocHecke
