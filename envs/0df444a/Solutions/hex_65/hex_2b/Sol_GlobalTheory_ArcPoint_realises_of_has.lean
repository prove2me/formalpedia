-- Prove2me | solution 1 for GlobalTheory.ArcPoint.realises_of_has
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:18:14.270902+00:00
-- url     : https://prove2.me/submissions/7628374b-ec8f-445f-ac87-dfd81952ba30

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_e2.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFieldOfValues
import Definitions.hex_69.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcTorsionValuesNormsIntegralPositive
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQT
import Definitions.hex_e6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePointsStatement
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcSeriesIntegralAlgebraicOverPowerSeriesStatement
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsObjectWithThetaPointOfDegenerationSeriesStatement
import Definitions.hex_ca.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPointsAllPrimePowerLevelsOfSingleObjectStatement
import Definitions.hex_94.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesAlgebraicClosureCompatibleStatement
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FullTorsionPolarizedCMObjectExtendsAlgClosedStatement
import Definitions.hex_0a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FullTorsionObjectExistsUniqueModuliPointStatement
import Definitions.hex_05.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsExtendValuation
import Theorems.hex_1e.hex_a3.Thm_GlobalTheory_ArcPoint_coord_scale
import Theorems.hex_21.hex_cf.Thm_GlobalTheory_ArcPoint_summable_evT
import Theorems.hex_a6.hex_54.Thm_GlobalTheory_ArcPoint_summable_txT
import Theorems.hex_74.hex_ac.Thm_GlobalTheory_ArcPoint_theta_scale
import Theorems.hex_28.hex_bd.Thm_GlobalTheory_Ex_UnitNorm_norms_of_arc_input
import Theorems.hex_b1.hex_fd.Thm_GlobalTheory_T_fullTorsionPolarizedCMObject_extends_algClosed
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.ArcPoint
theorem solution : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt →
    ThetaUnifAV → AllA fun {_} _ _ _ {_} {D} {_} {_} {_} {_} _ {O'} _ _ {_} a =>
    ∀ (K : Type) [Field K] [CharZero K] [Algebra (FractionRing O') K] (i : PowerSeries O' →+* K) (S : Ser a K i) (o : Full D K),
      S.Has o → AllC (RingHom.id _) i fun {C} _ _ gam u => ∃ (A : Lift a C) (r : ℕ → Cˣ) (o' : Full D C),
        A.ν.IntN ∧ Roots u r ∧ FullExt gam o o' ∧ Realises o' A.arc A.be u r := by
  intro hV h6 hU hH hT hE hA E _ _ _ H D l Xo c W₀ Y O' _ _ _ b ϖ a hb K _ _ _ i S o ho C _ _ _ _ _ gam u h₁ h₂ h₃ h₄
  have hL := hV.1.1
  haveI := o.closed
  haveI : CharZero C := (RingHom.charZero_iff gam.injective).1 inferInstance
  obtain ⟨A, r, hint, ⟨-, hAρ, hAζ, -⟩, hr', hser⟩ := S.val C gam u h₁ h₂ h₃ h₄
  have hr : Roots u r := ⟨Units.ext ((hr' 1).trans ((congrArg gam S.r_one).trans h₃.symm)), fun n m hn hm => Units.ext (by
    rw [Units.val_pow_eq_pow_val, hr', hr', ← map_pow, ← Units.val_pow_eq_pow_val, S.roots.2 n m hn hm])⟩
  obtain ⟨o', hext, hθ, hco⟩ := GlobalTheory.T.fullTorsionPolarizedCMObject_extends_algClosed hV h6 hU hH hT hE hA E H D K C gam o
  have hO : CExt O' ⊥ C := ⟨fun x => by rw [h₁]; exact h₂ _, fun x hx => by
    rw [Ideal.mem_bot.1 hx, map_zero, map_zero, norm_zero]; exact one_pos⟩
  obtain ⟨q, hq, -⟩ := (UnitNorm.norms_of_arc_input E H D l Xo c W₀ Y O' b ϖ a hb C hO A hint).2.2 u h₄
  refine ⟨A, r, o', hint, hr, hext, hr, ?_, fun n hn => Units.ext ?_, fun m hm p hp => ?_⟩
  · rw [hext.1, ho.1]; exact hAρ
  · rw [hext.2.1 n hn, ho.2.1 n hn]; exact hAζ n hn
  obtain ⟨⟨s, hs⟩, hw⟩ := hser m hm p hp
  refine ⟨fun x => summable_txT hq hm.pos.ne' _, theta_scale hL o' hm s hs (hθ _ _ (ho.2.2 m hm).1), fun j hj z t ht => ?_⟩
  obtain ⟨s', hs'⟩ := hw j hj z t ht
  exact ⟨fun x => summable_evT hq hm.pos.ne' hj.ne' _ _,
    coord_scale hL o' hm s' hs' (hco m j z _ hj ((ho.2.2 m hm).2 j hj z))⟩
