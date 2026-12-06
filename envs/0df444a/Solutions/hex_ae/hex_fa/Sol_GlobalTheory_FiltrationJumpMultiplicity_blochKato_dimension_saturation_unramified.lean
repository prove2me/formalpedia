-- Prove2me | solution 1 for GlobalTheory.FiltrationJumpMultiplicity.blochKato_dimension_saturation_unramified
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:43:10.00865+00:00
-- url     : https://prove2.me/submissions/227f2bca-44c4-44f6-8566-89026ff8da07

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_c3.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoDimensionFormulaConcretePeriodRings
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentsCrystallineLettersFinrank
import Definitions.hex_e9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedTrivialLocalStatement
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles
import Definitions.hex_4e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoDimensionSaturationUnramified
import Theorems.hex_d4.hex_74.Thm_GlobalTheory_BlochKatoTied_blochKatoDim_of_tied
import Theorems.hex_23.hex_d2.Thm_GlobalTheory_FiltrationJumpMultiplicity_finsum_multV_neg
import Theorems.hex_ff.hex_3f.Thm_GlobalTheory_FiltrationJumpMultiplicity_mem_H1fT_of_smul
import Theorems.hex_53.hex_79.Thm_GlobalTheory_H1fGeneratorBoundAlt_splits_of_good
import Theorems.hex_df.hex_dd.Thm_GlobalTheory_Per_Components_components_finrank
import Theorems.hex_a3.hex_a3.Thm_GlobalTheory_T_unramified_trivial_local
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N TensorProduct Module
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.FiltrationJumpMultiplicity
theorem solution : ∀ D : D7, Formalism.MainNotions.tableLineDegreeTwo.adm19 D := by
  intro D l _ K LL hA
  haveI := K.2
  haveI := LL.2
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ _ _ _ _ _ _ _ ρ hc hcrys
    letI : Fintype (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) := Fintype.ofFinite _
    have hBK := GlobalTheory.BlochKatoTied.blochKatoDim_of_tied l (D.loc l) (D.locA l) (D.locT l) K LL
      (GlobalTheory.H1fGeneratorBoundAlt.splits_of_good hA.2.2) V ρ hc hcrys
    rw [hBK, finsum_eq_sum_of_fintype]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    haveI := ((GlobalTheory.Per.Components.components_finrank l (D.loc l) (D.locA l) (D.locT l) K LL V ρ).1 τ).1
    exact (finsum_multV_neg _ ρ τ).symm
  · intro V _ _ _ _ _ _ _ _ _ _ _ ρ L hc _ κ a ha h
    refine mem_H1fT_of_smul _ ρ L hc κ a ?_ h
    intro h0
    exact ha (Subtype.ext h0)
  · exact GlobalTheory.T.unramified_trivial_local l (D.loc l) (D.locA l) (D.locT l) K LL
