-- Prove2me | solution 1 for GlobalTheory.UnrVacFixV.mem_latKAt_of_isStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:20:19.156436+00:00
-- url     : https://prove2.me/submissions/7bf5d73c-d8db-46b9-93a1-e70573c158df

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_0a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchFiniteSetVacuum
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnramifiedAwayDifferent
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_f9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceSchwartzBruhatVacuumConditionEqSmul
import Definitions.hex_6f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergLatticeSelfDualEveryFinitePlace
import Definitions.hex_af.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorLatticeStabiliserLeftPreservesVacuum
import Definitions.hex_20.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactFixesVacuumNonsplit
import Definitions.hex_3d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationLocalityUnitaryGroupVPairVWStatement
import Definitions.hex_0e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceBothStabilisersFixVacuumStatement
import Definitions.hex_f3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceVacuumEigenvalueOneStatement
import Definitions.hex_7f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFixesSphericalVacuumVector
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_75.hex_4c.Thm_GlobalTheory_VacFixKAt_mulVec_mem_latAt
import Theorems.hex_fa.hex_20.Thm_PI_PolynomialProperness_GN_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.UnrVacFixV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnrVacFixV
theorem _root_.solution {σ : E →ₐ[F] E} (B : Base F E) {n : ℕ} (X : Spc F E n) {K : Subgroup (UA σ X.J)}
    (hK : IsStab B K) (v : Pl F) {k : UA σ X.J} (hk : k ∈ KAt K (evFin F v)) : k ∈ GlobalTheory.InertSph.KAt σ X v := by
  obtain ⟨hkK, hU⟩ := hk
  have hL := ((hK k).1 hkK).2
  have hinv : mat k⁻¹ * mat k = 1 := Units.inv_mul k.1
  have hU' : At (evFin F v) (mat k⁻¹ - 1) := by
    intro u hu
    have h0 : u • (mat k - 1) = 0 := hU u hu
    have : mat k⁻¹ - 1 = -(mat k⁻¹ * (mat k - 1)) := by
      rw [Matrix.mul_sub, hinv, Matrix.mul_one, neg_sub]
    rw [this, smul_neg, ← Matrix.mul_smul, h0, Matrix.mul_zero, neg_zero]
  refine ⟨hU, fun z hz => ⟨?_, ?_⟩⟩
  · exact GlobalTheory.VacFixKAt.mulVec_mem_latAt X v _ hU (fun z hz => (hL z hz).1) hz
  · have hL' : ∀ z ∈ latHat X, mat k⁻¹ *ᵥ z ∈ latHat X := fun z hz => (hL z hz).2
    exact GlobalTheory.VacFixKAt.mulVec_mem_latAt X v _ hU' hL' hz
end GlobalTheory.UnrVacFixV
