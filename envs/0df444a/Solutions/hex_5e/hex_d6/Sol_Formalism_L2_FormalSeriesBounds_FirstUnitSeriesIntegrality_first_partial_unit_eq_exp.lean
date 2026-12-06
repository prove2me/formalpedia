-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.first_partial_unit_eq_exp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:05:53.606293+00:00
-- url     : https://prove2.me/submissions/b80ec044-d5f1-46de-b46a-ae8ce77e93cb

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Theorems.hex_a3.hex_0f.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_constant_zero_multiplication_triple
import Theorems.hex_af.hex_06.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ev_ex
import Theorems.hex_f2.hex_7c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_multiplication_constantCoeff_zero
import Theorems.hex_91.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_FK_self
import Theorems.hex_28.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_const_ev
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_3f.hex_44.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_add
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_4c.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sub
import Theorems.hex_56.hex_26.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_eval_points_two
import Theorems.hex_af.hex_44.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_h_const
import Theorems.hex_67.hex_49.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_toK_self
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
variable {dd : ℕ}
theorem double_multiplication_succ (G : FGLaw C dd) (n : ℕ) (i : Fin dd) :
    mm2 G (n + 1) i = ev ![mm2 G n, pt C (n := 2) dd 0] (G.F i) := by
  have h1 : Z0 (![pt C (n := 2) dd 0] : Fin 1 → Pt C 2 dd) := fun k j => by fin_cases k; exact z0_pt 0 j
  have h2 : Z0 (![mulL G.F n, pt C dd 0] : Fin 2 → Pt C 1 dd) := fun k j => by
    fin_cases k
    · exact multiplication_constantCoeff_zero G n j
    · exact z0_pt 0 j
  show ev ![pt C (n := 2) dd 0] (ev ![mulL G.F n, pt C dd 0] (G.F i)) = _
  rw [ev_ev h2 h1]
  congr 1
  funext k j
  fin_cases k
  · rfl
  · exact ev_X h1 0 j
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
variable {dd : ℕ}
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]
theorem solution (Y : FBChart C V O dd) (n : ℕ) : p1 Y n = ex (gg Y n + Y.h - gg Y (n + 1)) := by
  have hph : Y.B.ph1 = ex (ev (n := 3) ![pt C dd 0, pt C dd 2] Y.h + ev (n := 3) ![pt C dd 1, pt C dd 2] Y.h -
      ev (n := 3) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1), pt C dd 2] Y.h) := by
    have := Y.gauge.ph1
    rwa [toK_self, FK_self] at this
  have h3 := constant_zero_multiplication_triple Y n
  have hA : Z0 (![pt C (n := 3) dd 0, pt C dd 2] : Fin 2 → Pt C 3 dd) := fun k j => by
    fin_cases k
    · exact z0_pt 0 j
    · exact z0_pt 2 j
  have hB : Z0 (![pt C (n := 3) dd 1, pt C dd 2] : Fin 2 → Pt C 3 dd) := fun k j => by
    fin_cases k
    · exact z0_pt 1 j
    · exact z0_pt 2 j
  have hPP : Z0 (![pt C (n := 3) dd 0, pt C dd 1] : Fin 2 → Pt C 3 dd) := fun k j => by
    fin_cases k
    · exact z0_pt 0 j
    · exact z0_pt 1 j
  have hadd : ∀ j, constantCoeff (addOf Y.B.G.F (pt C (n := 3) dd 0) (pt C dd 1) j) = 0 := fun j =>
    const_ev hPP (Y.B.G.const j)
  have hC : Z0 (![addOf Y.B.G.F (pt C (n := 3) dd 0) (pt C dd 1), pt C dd 2] : Fin 2 → Pt C 3 dd) := fun k j => by
    fin_cases k
    · exact hadd j
    · exact z0_pt 2 j
  have hE0 : constantCoeff (ev (n := 3) ![pt C dd 0, pt C dd 2] Y.h + ev (n := 3) ![pt C dd 1, pt C dd 2] Y.h -
      ev (n := 3) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1), pt C dd 2] Y.h) = 0 := by
    rw [map_sub, map_add, const_ev hA (h_const Y), const_ev hB (h_const Y), const_ev hC (h_const Y)]
    simp
  unfold p1
  rw [hph, ev_ex h3 _ hE0, ev_sub h3, ev_add h3, ev_ev hA h3, ev_ev hB h3, ev_ev hC h3]
  congr 1
  have eA : (fun k i => ev ![mm2 Y.B.G n, pt C (n := 2) dd 0, pt C (n := 2) dd 1]
      ((![pt C (n := 3) dd 0, pt C dd 2] : Fin 2 → Pt C 3 dd) k i)) = ![mm2 Y.B.G n, pt C (n := 2) dd 1] := by
    funext k i
    fin_cases k
    · exact ev_X h3 0 i
    · exact ev_X h3 2 i
  have eB : (fun k i => ev ![mm2 Y.B.G n, pt C (n := 2) dd 0, pt C (n := 2) dd 1]
      ((![pt C (n := 3) dd 1, pt C dd 2] : Fin 2 → Pt C 3 dd) k i)) = ![pt C (n := 2) dd 0, pt C (n := 2) dd 1] := by
    funext k i
    fin_cases k
    · exact ev_X h3 1 i
    · exact ev_X h3 2 i
  have eC : (fun k i => ev ![mm2 Y.B.G n, pt C (n := 2) dd 0, pt C (n := 2) dd 1]
      ((![addOf Y.B.G.F (pt C (n := 3) dd 0) (pt C dd 1), pt C dd 2] : Fin 2 → Pt C 3 dd) k i)) =
      ![mm2 Y.B.G (n + 1), pt C (n := 2) dd 1] := by
    funext k i
    fin_cases k
    · show ev ![mm2 Y.B.G n, pt C (n := 2) dd 0, pt C (n := 2) dd 1]
          (ev ![pt C (n := 3) dd 0, pt C dd 1] (Y.B.G.F i)) = mm2 Y.B.G (n + 1) i
      rw [ev_ev hPP h3, double_multiplication_succ]
      congr 1
      funext k' j
      fin_cases k'
      · exact ev_X h3 0 j
      · exact ev_X h3 1 j
    · exact ev_X h3 2 i
  rw [eA, eB, eC, PartialDerivEval.eval_points_two]
  rfl
