-- Prove2me | solution 1 for Formalism.MainNotions.ArcLiftingSetup.killer_module_of_pi_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:22:50.853252+00:00
-- url     : https://prove2.me/submissions/ea942ac2-dee2-4318-b01b-4d7b73a6cd16

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_9f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DivisibilityInvariantMulLinear
import Theorems.hex_5b.hex_6c.Thm_P2M_Formalism_MainNotions_ArcLiftingSetup__D_smulA_308cfdd6df7d
import Theorems.hex_8f.hex_78.Thm_P2M_Formalism_MainNotions_ArcLiftingSetup__A_letE_d51e2b292398
import Theorems.hex_c0.hex_ca.Thm_Formalism_ExponentWindows_aeval_sub_eval_one_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.ArcLiftingSetup
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.ArcLiftingSetup
theorem _root_.solution (h : Pi0Stable W) : KillerModCore W := by
  intro _ T c ell JS w _ _ hw
  have hst : ∀ u ∈ piNc W T c, W.γ T u ∈ piNc W T c := by
    rintro _ ⟨y, hy, hc, rfl⟩
    obtain ⟨u, hu, hπ⟩ := h
    refine ⟨u • W.γD T W.gam y, ⟨(W.N T).smul_mem _ (W.N_Γ T _ y hy.1), fun δ hδ => ?_⟩, ?_, ?_⟩
    · rw [γD_smulA, hu δ hδ, ← W.γD_mul, mul_comm, W.γD_mul, hy.2 δ hδ]
    · rw [smul_comm, ← γA_letE W W.gam c, ← γD_smulA, hc]
    · change W.γD T W.gam (W.π₀ • y) = _
      rw [γD_smulA, hπ, mul_smul]
  exact Formalism.ExponentWindows.aeval_sub_eval_one_smul_mem O (W.DD T) (W.γ T) (piNc W T c) hst (PPO W ell JS) w hw
end Formalism.MainNotions.ArcLiftingSetup
