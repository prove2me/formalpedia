-- Prove2me | solution 1 for GlobalTheory.IsoPhaseRat.phase_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:23:22.929423+00:00
-- url     : https://prove2.me/submissions/06f2c542-b07a-4b2e-acfe-1cd10e3eeac1

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_8b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseRationalValue
import Theorems.hex_61.hex_bd.Thm_GlobalTheory_IsoPhaseRat_trace_inclR
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_c3.hex_de.Thm_GlobalTheory_RatRow_phase
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_89.hex_7a.Thm_GlobalTheory_UnipMass_hA_incV
import Theorems.hex_ce.hex_ad.Thm_GlobalTheory_UnipMass_incM_mulVec_incV
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory GlobalTheory.IsoPhaseRat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.IsoPhaseRat
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (d d₁ : ℕ) (W : Spc F E d)
    (H' : Plane E d d₁) (w : Fin d₁ → E), ∀ γ ∈ ratU σ W.J, ∃ c : F,
      GlobalTheory.IsoPhase.phase σ W H' w γ = algebraMap F (AF F) c := by
  intro F E _ _ _ _ _ σ d d₁ W H' w γ hγ
  have hγi : γ⁻¹ ∈ ratU σ W.J := inv_mem hγ
  obtain ⟨g, hg⟩ := Subgroup.mem_subgroupOf.1 hγi
  have hm : mat γ⁻¹ = incM F (g : Matrix (Fin d) (Fin d) E) := by
    ext i j
    show ((γ⁻¹ : UA σ W.J) : GL (Fin d) (AE F E)) i j = _
    rw [← hg]
    rfl
  refine ⟨-Algebra.trace F E (form σ W.J (H'.ι *ᵥ w) ((g : Matrix (Fin d) (Fin d) E) *ᵥ H'.y)), ?_⟩
  rw [GlobalTheory.IsoPhase.phase, hm, GlobalTheory.UnipMass.incM_mulVec_incV, GlobalTheory.UnipMass.hA_incV, trace_inclR, map_neg]
end GlobalTheory.IsoPhaseRat
