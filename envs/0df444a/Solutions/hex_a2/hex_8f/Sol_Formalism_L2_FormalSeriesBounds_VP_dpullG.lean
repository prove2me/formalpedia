-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.dpullG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:59:14.325051+00:00
-- url     : https://prove2.me/submissions/b069b292-afb1-4ed5-ba34-7caf4bb3db2e

import Definitions.hex_ac.hex_2f.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfUnitGerm
import Definitions.hex_38.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValG
import Theorems.hex_88.hex_aa.Thm_Formalism_L2_FormalSeriesBounds_VP_linPull_DofN
import Theorems.hex_0e.hex_c6.Thm_Formalism_L2_FormalSeriesBounds_VP_pderiv_linPull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  {Var : Type} [Fintype Var] {n : ℕ}
variable (Y : FBChart C V O dd) (M : Var → Fin n × Fin dd → C)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (b0 : Fin n) (u : Fin dd → C) (c : Var → C)
    (hc : ∀ b i, ∑ x, c x * M x (b, i) = if b = b0 then u i else 0) (F : PS C n dd) :
    linPull Y M (DofN (Y.B.FK C) b0 u F) = ∑ x, c x • MvPowerSeries.pderiv C x (linPull Y M F) := by
  have key : ∀ b j, ∑ x, c x • ((∑ i, MvPowerSeries.C (M x (b, i)) * RR Y M b i j) *
      linPull Y M (MvPowerSeries.pderiv C (b, j) F)) =
      (∑ i, MvPowerSeries.C (if b = b0 then u i else 0) * RR Y M b i j) *
        linPull Y M (MvPowerSeries.pderiv C (b, j) F) := by
    intro b j
    simp_rw [← hc b]
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, MvPowerSeries.smul_eq_C_mul, mul_assoc]
    exact Finset.sum_comm
  rw [linPull_DofN]
  simp only [pderiv_linPull, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]; arg 2; ext b; rw [Finset.sum_comm]
  simp only [key]
  rw [Finset.sum_eq_single b0 (fun b _ hb => by simp [hb]) (by simp)]
  simp
end Formalism.L2.FormalSeriesBounds.VP
