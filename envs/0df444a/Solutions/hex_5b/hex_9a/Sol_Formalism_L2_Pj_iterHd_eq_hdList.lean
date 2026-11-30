-- Prove2me | solution 1 for Formalism.L2.Pj.iterHd_eq_hdList
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:37:39.346731+00:00
-- url     : https://prove2.me/submissions/ff3ac41c-dbae-4b78-8975-a45ecd26973a

import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelPf
import Definitions.hex_71.hex_ff.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelHolds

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
  {y : PtsG G la → E.Pt' la} (hw : ∀ ζ, FromW ζ (y ζ))
namespace Formalism.L2.Pj
theorem _root_.solution (l : List (Idx D j G.N →₀ ℕ)) (x : LamL (hsW hw)) :
    iterHd (hdL (hsW hw)) l x = hdList (hsW hw) l x := by
  induction l with
  | nil => rfl
  | cons β l ih => rw [iterHd_cons, hdList_cons, ih]
end Formalism.L2.Pj
