-- Prove2me | solution 1 for GlobalTheory.ConeFinVanish.exists_trace_eq_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:13:57.777511+00:00
-- url     : https://prove2.me/submissions/17ab285a-64d4-4307-8ee8-5347a7b314bf

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_95.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianOfSkew
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompact
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimeAdditiveCharacterUnramified
import Definitions.hex_59.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNatMulIntegralMatricesSubsetOpenAddSubgrou
import Definitions.hex_4a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleIdentity
import Theorems.hex_f1.hex_a4.Thm_GlobalTheory_ThK_HypSplit_invol
import Theorems.hex_76.hex_b5.Thm_GlobalTheory_TraceAnnCompact_trace_traceDual_mul
import Theorems.hex_a1.hex_50.Thm_GlobalTheory_WeilM_IsQuad_invol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeFinVanish
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ConeFinVanish
theorem _root_.solution (hcm : IsCMExt F E σ) (i : Fin (Module.finrank F E)) : ∃ c : AE F E,
    ∀ (a : AF F) (l : AE F E), Algebra.trace (AF F) (AE F E) (l * cA σ (a • c)) = a * GlobalTheory.IdeleDecay.coord F E l i := by
  classical
  refine ⟨inclR (F := F) (AF F) (σ ((Module.finBasis F E).traceDual i)), fun a l => ?_⟩
  have hc : ∀ e : E, cA σ (inclR (F := F) (AF F) e) = inclR (F := F) (AF F) (σ e) := fun e => rfl
  rw [map_smul, hc, GlobalTheory.ThK.HypSplit.invol hcm, mul_smul_comm, map_smul, smul_eq_mul, mul_comm l]
  exact congrArg (a * ·) (GlobalTheory.TraceAnnCompact.trace_traceDual_mul (AF F) (Module.finBasis F E) i l)
end GlobalTheory.ConeFinVanish
