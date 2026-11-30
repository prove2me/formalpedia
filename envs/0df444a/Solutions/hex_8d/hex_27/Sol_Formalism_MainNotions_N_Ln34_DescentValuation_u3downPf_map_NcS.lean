-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.DescentValuation.u3downPf_map_NcS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:16:24.141555+00:00
-- url     : https://prove2.me/submissions/bc9a10a2-ad60-4589-a428-f30939a40431

import Definitions.hex_83.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_UpPositionHypothesis
import Definitions.hex_ec.hex_57.Def_Formalism_SharpRestriction_LevelLetterCocycles_UpPositionOfModels
import Definitions.hex_0e.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfA
import Definitions.hex_7e.hex_17.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ClassMapPf
import Definitions.hex_6a.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdCondition
import Definitions.hex_a3.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3downPfFildRConst
import Definitions.hex_d8.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_WLocal
import Definitions.hex_76.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DescentValuation
import Theorems.hex_05.hex_a0.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_map_DelS
import Theorems.hex_40.hex_ce.Thm_Formalism_MainNotions_N_Ln34_map_letA_smul
import Theorems.hex_84.hex_37.Thm_Formalism_MainNotions_N_Ln34_mem_NcS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
open Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UnivLinkPf
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Ln34.DescentValuation
theorem _root_.solution {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (h1 : IsCrys PD T₁.ρ)
    (h2 : IsCrys PD T₂.ρ) (c : ZMod n) {x : W.DD T₁} (hx : x ∈ NcS W T₁ c) : W.map F x ∈ NcS W T₂ c := by
  rw [mem_NcS] at hx ⊢
  exact ⟨W.map_N F h1 h2 x hx.1, univLinkPf_map_DelS W F hx.2.1, by rw [← map_letA_smul, hx.2.2]⟩
end Formalism.MainNotions.N.Ln34.DescentValuation
