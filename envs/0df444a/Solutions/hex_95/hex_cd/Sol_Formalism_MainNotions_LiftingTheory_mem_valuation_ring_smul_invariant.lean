-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.mem_valuation_ring_smul_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:14:05.480729+00:00
-- url     : https://prove2.me/submissions/a4541d30-4023-4c5d-9dd6-9bc4235902c9

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_33.hex_dd.Thm_Formalism_MainNotions_LiftingTheory_tr_toLL_smul
import Theorems.hex_a8.hex_ea.Thm_Formalism_MainNotions_LiftingTheory_tr_v_pow
import Theorems.hex_74.hex_25.Thm_Formalism_MainNotions_LiftingTheory_tr_pLL_ne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (hO : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x)
    (c : LL) (t : ℚ) (hc : v c = (t : WithTop ℚ)) {b : LetA O n} (hb : b ∈ W.AΔ) :
    InWachLocalised W (c • toLL b) := by
  have hk : 0 ≤ v (c * (PD.p : LL) ^ ⌈-t⌉₊) := by
    rw [AddValuation.map_mul, hc, tr_v_pow W, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
    have := Nat.le_ceil (-t)
    linarith
  obtain ⟨o, ho⟩ := hO _ hk
  refine ⟨⌈-t⌉₊, o • b, W.AΔ.smul_mem hb o, ?_⟩
  rw [tr_toLL_smul, ho, smul_smul]
  congr 1
  field_simp [tr_pLL_ne W]
end Formalism.MainNotions.LiftingTheory
