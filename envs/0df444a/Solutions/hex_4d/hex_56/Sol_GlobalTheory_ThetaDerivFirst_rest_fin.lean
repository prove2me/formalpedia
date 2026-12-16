-- Prove2me | solution 1 for GlobalTheory.ThetaDerivFirst.rest_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:31:48.693994+00:00
-- url     : https://prove2.me/submissions/11f328bb-ebd0-4f8d-9428-d2ba15c889e4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_a4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelDecay
import Definitions.hex_e9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLineGoodModelPolynomialStatement
import Definitions.hex_c0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairThetaUniformBoundFamilyStatement
import Definitions.hex_d9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMatchedDescentIdentity
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Filter Topology
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.ThetaDerivFirst
namespace GlobalTheory.ThetaDerivFirst
theorem _root_.solution {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (f : SInf F κ) {φ : (κ → Af F) → ℂ}
    (hφ : φ ∈ SB (κ → Af F)) : Rest (evI F) ⇑f (fun x : κ → AF F => φ fun i => (x i).2) := by
  refine ⟨fun x z hz => congrArg φ (funext fun i => ?_), Submodule.subset_span ⟨f, φ, hφ, rfl⟩⟩
  have hu : evI F ((0, 1) : AF F) = 0 := map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace F)
  have h2 : (1 : Af F) * (z i).2 = 0 := congrArg Prod.snd (congrFun (hz _ hu) i)
  show (x i).2 + (z i).2 = (x i).2
  rw [one_mul] at h2
  rw [h2, add_zero]
end GlobalTheory.ThetaDerivFirst
