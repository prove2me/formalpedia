-- Prove2me | solution 1 for GlobalTheory.ThK.LiftAdm.mem_SB_of_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:58:45.435216+00:00
-- url     : https://prove2.me/submissions/423df669-1ad0-4afc-8128-87b3fe0af461

import Mathlib
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensional
import Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldLP
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSBZero
import Definitions.hex_81.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitUnitaryLiftTendstoOne
import Definitions.hex_f9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearFunctionalGoodPlace
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRationalDarbouxFixesThetaDistributionStatement
import Definitions.hex_e2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticHermitianSkewStatement
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicIntegrableOnDomainStatement
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSpanLocalTensorsStatement
import Definitions.hex_b1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlNormalFormStatement
import Definitions.hex_59.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLatticeStatement
import Definitions.hex_fe.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedIsAdmissibleStatement
import Definitions.hex_f3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousGlReindex
import Theorems.hex_55.hex_75.Thm_GlobalTheory_ThK_LiftAdm_tens_setAt
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_25.hex_00.Thm_GlobalTheory_IsSaturatedSubmodule_smul_mem_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_b6.hex_67.Thm_GlobalTheory_T_schwartz_span_local_tensors
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar GlobalTheory.ThK.TowerInt
open GlobalTheory.ThK.LiftConst GlobalTheory.ThK.SplitInv GlobalTheory.ThK.CoinvFin GlobalTheory.SplitUnitLift
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LiftAdm
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {κ : Type} {v : Pl F}
variable [Fintype κ]
namespace GlobalTheory.ThK.LiftAdm
theorem _root_.solution {φ : (κ → Fv F v) → ℂ} {r : (κ → AF F) → ℂ} (hr : Rest (evFin F v) φ r) (h0 : r ≠ 0) :
    φ ∈ SB (κ → Fv F v) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  let p : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ → Fv F v) → ℂ) := LinearMap.funLeft ℂ ℂ (setAt v x)
  have hp : ∀ (χ : (κ → Fv F v) → ℂ) (s : (κ → AF F) → ℂ), (∀ x z, At (evFin F v) z → s (x + z) = s x) →
      p (tens (evFin F v) χ s) = s x • χ := fun χ s hs => funext fun t => by
    show tens (evFin F v) χ s (setAt v x t) = _
    rw [tens_setAt hs, mul_comm]; rfl
  have h : p (tens (evFin F v) φ r) ∈ SB (κ → Fv F v) := by
    refine (Submodule.span_le (p := (SB (κ → Fv F v)).comap p)).2 ?_ (GlobalTheory.T.schwartz_span_local_tensors F v κ hr.2)
    rintro _ ⟨χ, s, hχ, hs, rfl⟩
    show p (tens (evFin F v) χ s) ∈ SB (κ → Fv F v)
    rw [hp χ s (hs χ hχ).1]
    exact Submodule.smul_mem _ _ hχ
  rw [hp φ r hr.1] at h
  exact (Submodule.smul_mem_iff _ hx).1 h
end GlobalTheory.ThK.LiftAdm
