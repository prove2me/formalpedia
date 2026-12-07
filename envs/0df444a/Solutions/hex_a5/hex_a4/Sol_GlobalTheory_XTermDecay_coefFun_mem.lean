-- Prove2me | solution 1 for GlobalTheory.XTermDecay.coefFun_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:37:40.280643+00:00
-- url     : https://prove2.me/submissions/b0790cd4-9496-4b48-8d2f-0db1a1d2048b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosureStatement
import Definitions.hex_02.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizerStatement
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSmulSemi
import Definitions.hex_10.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTranslationSeminormBoundStatement
import Definitions.hex_11.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCharacterSeminormBoundStatement
import Definitions.hex_54.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyFiniteDimSpanStatement
import Definitions.hex_79.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSchwartzFiniteValuesStatement
import Definitions.hex_0f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCharacterMinusOneStatement
import Definitions.hex_f2.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticTraceBasisExistsStatement
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Theorems.hex_b4.hex_30.Thm_GlobalTheory_XTermDecay_coefFun_pureA
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.XTermDecay
open GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic GlobalTheory.DiffDecay
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.XTermDecay
theorem _root_.solution (β : ((κ → Af F) → ℂ) →ₗ[ℂ] ℂ) : ∀ Φ ∈ schA F κ, coefFun β Φ ∈ LinearMap.range (coeL (F := F) (κ := κ)) := by
  have : schA F κ ≤ (LinearMap.range (coeL (F := F) (κ := κ))).comap (coefFun β) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, g, -, rfl⟩
    exact ⟨_, (coefFun_pureA β f g).symm⟩
  exact this
end GlobalTheory.XTermDecay
