-- Prove2me | solution 1 for GlobalTheory.DetOmPull.charts_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:49:46.99758+00:00
-- url     : https://prove2.me/submissions/b06f8a50-e8c4-4423-a7af-26bee5fe51d7

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_2b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartLieBasisMatrices
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_de.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionsRestrictAlongBaseChangeStatement
import Definitions.hex_74.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetOmPullbackIso
import Theorems.hex_ca.hex_91.Thm_GlobalTheory_DetOmPull_lie_pull
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7e.hex_76.Thm_GlobalTheory_AbelianLocusNormalisation_isProper_of_isProjOver
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_1e.hex_ab.Thm_GlobalTheory_ModelChart_exists_open_isDomain
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_SpreadAb_isProper_of_isProjOver
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_db.hex_24.Thm_GlobalTheory_T_sections_restrict_along_base_change
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_ThetaDescent_isProper_of_isProjOver
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_TopOfFamily_isLocallyNoetherian
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.DetOmPull
open GlobalTheory.FlagMod GlobalTheory.Reg
namespace GlobalTheory.DetOmPull
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} (X Z : GMod Xo c) (π : Z.X ⟶ X.X) (m : SABMap Z.t X.t π)
    (hX : ⨆ M : MChart X, M.U = ⊤) : ⨆ M : MChart Z, M.U = ⊤ := by
  have := GlobalTheory.ThetaDescent.isProper_of_isProjOver Z.proj
  have : IsLocallyNoetherian Z.X := LocallyOfFiniteType.isLocallyNoetherian Z.s
  have : GlobalTheory.IsNormalScheme Z.X := GlobalTheory.IsNormalScheme.of_pred Z.normal
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨M, hM⟩ : ∃ M : MChart X, π z ∈ M.U := Opens.mem_iSup.1 (hX.ge trivial)
  obtain ⟨W, hzW, hW⟩ := GlobalTheory.ModelChart.exists_open_isDomain Z.X z
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hle⟩ := Z.X.isBasis_affineOpens.exists_subset_of_mem_open
    (show z ∈ ((π ⁻¹ᵁ M.U ⊓ W : Z.X.Opens) : Set Z.X) from ⟨hM, hzW⟩) (π ⁻¹ᵁ M.U ⊓ W).isOpen
  have hVM : V ≤ π ⁻¹ᵁ M.U := fun q hq => (hle hq).1
  have hVW : V ≤ W := fun q hq => (hle hq).2
  obtain ⟨θ, hθ, nz⟩ := GlobalTheory.T.sections_restrict_along_base_change X.t Z.t π m M.U V hVM M.θ M.θ_mem M.θ_ne
  obtain ⟨v₀, hlie⟩ := lie_pull X Z π m M V hV hVM
  exact Opens.mem_iSup.2 ⟨⟨V, hV, hW V hzV hVW, θ, hθ, nz, M.n, v₀,
    fun a => (M.ρ a).map (π.appLE M.U V hVM).hom, hlie⟩, hzV⟩
end GlobalTheory.DetOmPull
