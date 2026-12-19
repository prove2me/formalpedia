-- Prove2me | solution 1 for UpperTheory.V.Z.J.D.Dc.indepOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T12:49:32.223485+00:00
-- url     : https://prove2.me/submissions/c1f31cdb-19d1-4e3b-9e74-ce8bd1ae7b6c

import Definitions.hex_4f.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_IsTheta
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_05.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsNondegenerateRightInvariantFormOfCompactQu
import Definitions.hex_2e.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UnitaryAdelicGroupTopology
import Definitions.hex_e7.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsCompactFundamentalSetUnitary
import Definitions.hex_f7.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsEquivariantProjectionsOfSumIrreducible
import Definitions.hex_97.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemISupAutomorphicRepsOfInvariantForm
import Definitions.hex_78.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_DecompA
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.J UpperTheory.V.Z.J.D UpperTheory.V.Z.J.D.Dc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n m : ℕ} {Y D : Type} [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup D] [Module ℂ D]
namespace UpperTheory.V.Z.J.D.Dc
theorem _root_.solution {M N J K : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] (σ : J → Submodule ℂ N)
    (hind : iSupIndep σ) (Yv : J → Submodule ℂ M) (Tt : K → M →ₗ[ℂ] N) (hY : ∀ i, ∀ y ∈ Yv i, ∀ t, Tt t y ∈ σ i)
    (hsep : ∀ i, ∀ y ∈ Yv i, (∀ t, Tt t y = 0) → y = 0) : iSupIndep Yv := by
  intro i
  rw [Submodule.disjoint_def]
  intro y hy hy'
  refine hsep i y hy fun t => ?_
  have h1 : (⨆ j, ⨆ _ : j ≠ i, Yv j) ≤ (⨆ j, ⨆ _ : j ≠ i, σ j).comap (Tt t) :=
    iSup₂_le fun j hj z hz => Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (hY j z hz t))
  exact (Submodule.disjoint_def.1 (hind i)) _ (hY i y hy t) (h1 hy')
end UpperTheory.V.Z.J.D.Dc
