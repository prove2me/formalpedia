-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.tr_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:21:11.288562+00:00
-- url     : https://prove2.me/submissions/74794672-6b9b-4df9-81b5-11dd21a9a207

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
import Theorems.hex_4f.hex_16.Thm_Formalism_MainNotions_LiftingTheory_tr_quot_mem
import Theorems.hex_98.hex_72.Thm_P2M_Formalism_MainNotions_LiftingTheory_tr____const_25fed2efa5c9
import Theorems.hex_b1.hex_44.Thm_P2M_Formalism_MainNotions_LiftingTheory_tr____ne_469750bb9649
import Theorems.hex_9a.hex_d2.Thm_P2M_Formalism_MainNotions_LiftingTheory_tr_const___d9f81d43970b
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
theorem _root_.solution [IsDomain O] (W : LocWach PD LL O v n) (h9 : UniformizerRingClause W) {a : LetA O n}
    (ha : a ∈ W.AΔ) :
    ∃ (c : ZMod n → O) (b : LetA O n), b ∈ W.AΔ ∧ a = (fun i => PowerSeries.C (c i)) + b * W.π₀ := by
  obtain ⟨f, hf, -⟩ := h9.2.1 a ha
  have hs : ∀ i, PowerSeries.HasSubst (W.π₀ i) := fun i =>
    PowerSeries.HasSubst.of_constantCoeff_zero' (tr_π₀_const W h9 i)
  let g : ZMod n → PowerSeries O := fun i => PowerSeries.mk fun k => PowerSeries.coeff (k + 1) (f i)
  have hab : a = (fun i => PowerSeries.C (PowerSeries.constantCoeff (f i))) +
      (fun i => PowerSeries.subst (W.π₀ i) (g i)) * W.π₀ := by
    funext i
    have h : (PowerSeries.C (PowerSeries.constantCoeff (f i)) : PowerSeries O) =
        algebraMap O (PowerSeries O) (PowerSeries.constantCoeff (f i)) := rfl
    rw [hf i, Pi.add_apply, Pi.mul_apply]
    conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const (f i)]
    rw [← PowerSeries.coe_substAlgHom (hs i), map_add, map_mul, PowerSeries.substAlgHom_X, h,
      AlgHom.commutes]
    ring
  refine ⟨_, _, ?_, hab⟩
  refine tr_quot_mem W (x := W.π₀) (y := a - fun i => PowerSeries.C (PowerSeries.constantCoeff (f i)))
    h9.1 (tr_π₀_ne W h9) ?_ ?_
  · exact W.AΔ.sub_mem ha fun δ _ => tr_const_γ W δ _
  · conv_lhs => rw [hab]
    ring
end Formalism.MainNotions.LiftingTheory
