-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.iwf_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:34:31.608728+00:00
-- url     : https://prove2.me/submissions/65df0d28-ccbb-4500-a3b2-7ce7a9f24941

import Mathlib
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_29.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteria
import Definitions.hex_ff.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFacts
import Definitions.hex_4a.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_IwfLeOneOfPowMul
import Theorems.hex_66.hex_bd.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_iwf_le_one_of_pow_mul
import Theorems.hex_b0.hex_fc.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_iwf_lt_one
import Theorems.hex_8b.hex_be.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_iwf_exists_small
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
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
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4
theorem _root_.solution {w : Pl E} (σ : w.adicCompletion E →+* w.adicCompletion E) (hσ : Continuous σ)
    {x : w.adicCompletion E} (hx : Valued.v x ≤ 1) : Valued.v (σ x) ≤ 1 := by
  obtain ⟨y, hy0, hy⟩ := iwf_exists_small w
  have hσy : σ y ≠ 0 := (map_ne_zero σ).2 hy0
  refine iwf_le_one_of_pow_mul ((Valuation.ne_zero_iff
    (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ)))).2 hσy) fun n => ?_
  have h : Valued.v (x ^ n * y) < 1 := by
    rw [map_mul, map_pow]
    calc Valued.v x ^ n * Valued.v y ≤ 1 * Valued.v y := mul_le_mul' (pow_le_one₀ zero_le' hx) le_rfl
      _ < 1 := by rwa [one_mul]
  have := iwf_lt_one σ hσ h
  rwa [map_mul, map_pow, map_mul, map_pow] at this
end PositivityTheory.Rg.Bc.ArchbcB.B.M4
