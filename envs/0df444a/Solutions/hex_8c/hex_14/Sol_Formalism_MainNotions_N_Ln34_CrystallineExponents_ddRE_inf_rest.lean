-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CrystallineExponents.ddRE_inf_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:16:48.780299+00:00
-- url     : https://prove2.me/submissions/3de18134-47c9-4ef1-9f1c-6916d4303247

import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
import Definitions.hex_d0.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ConstantCoeffQZeroEqP
import Theorems.hex_da.hex_58.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_filV_sep
import Theorems.hex_79.hex_3c.Thm_Formalism_MainNotions_UnusedSlot80_LevR_dR_sep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CrystallineExponents
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Ln34.CrystallineExponents
theorem _root_.solution (T : LocLat G Qp LL O) (τ : K →ₐ[Qp] LL) :
    DdRE PD T.ρ τ ⊓ (⨆ (τ' : K →ₐ[Qp] LL) (_ : τ' ≠ τ), DdRE PD T.ρ τ') = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun z hz => filV_sep PD (LL := LL) z fun a => ?_
  exact Formalism.MainNotions.UnusedSlot80.LevR.dR_sep T.ρ τ a
    ⟨(Submodule.mem_inf.1 hz).1, Submodule.mem_sup_right (Submodule.mem_inf.1 hz).2⟩
end Formalism.MainNotions.N.Ln34.CrystallineExponents
