-- Prove2me | solution 1 for Formalism.L2.Pj.LiftModel.low_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:58:59.566708+00:00
-- url     : https://prove2.me/submissions/ec04b98c-4c5f-4260-a53b-c2deff1f969a

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la} {hs : ∀ ζ, SecPt ζ (y ζ)} {g0 : B.Cusp j wF} {T : ℕ}
open Formalism.L2.Pj.LiftModel
variable (M : LiftModel G la y hs g0 T)
namespace Formalism.L2.Pj.LiftModel
theorem _root_.solution (i : Fin (WeightFamilies.dimY D j)) :
    M.Low 1 (M.ι (sfr (xplus X E hM) la G.w i.succ : Lw (xplus X E hM) la G.w)) := fun β => by
  by_cases hβ : β = 0
  · subst hβ
    rw [M.hd_zero, map_zero, Nat.sub_zero, pow_one]
    exact Ideal.subset_span ⟨i, rfl⟩
  · have : Finsupp.degree β ≠ 0 := fun h => hβ ((Finsupp.degree_eq_zero_iff _).1 h)
    rw [show 1 - Finsupp.degree β = 0 by omega, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
end Formalism.L2.Pj.LiftModel
