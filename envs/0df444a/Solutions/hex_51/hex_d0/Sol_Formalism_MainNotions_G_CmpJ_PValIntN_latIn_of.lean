-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PValIntN.latIn_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:04:35.3804+00:00
-- url     : https://prove2.me/submissions/ed5ddb0f-939d-4340-8261-f84c62900415

import Definitions.hex_b7.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypVin
import Definitions.hex_1c.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocCore
import Definitions.hex_ff.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypVinRec
import Theorems.hex_e7.hex_73.Thm_Formalism_L2_G_RelativeIndexFlags_frlat_re
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PValIntN
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D} {u : D.what₂.Word} {w : D.what₂.places.Pl}
  {hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w hg)} {Lv : Levels Fl} {j : ℕ}
  (hj : j + 1 ≤ D.R.m) {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P}
set_option maxHeartbeats 8000000
namespace Formalism.MainNotions.G.CmpJ.PValIntN
theorem _root_.solution {Fo : FormsIn M (j + 1) hj} {Lc : LocIn X u w hg Lv j Fo.Ch}
    {pos : (Σ v : Fin (Fl.Pj (j + 1)).nV, Fin ((Fl.Pj (j + 1)).n' v)) ≃ D.what₂.Tau} {β : Fo.Ch}
    (hfr : FrRatJ (Lc.t β) Lc.B) (H : LatTies hj w Fo β (Lc.Lb β)) : LatIn (stepInOf hj Fo Lc pos) w β where
  prime := hg.1
  resChar := rfl
  siteGood_prime_torsion := H.siteGood_prime_torsion
  alg := fun v a => (X.g u w hg).spl_alg _ ((X.g u w hg).pl v).2 a
  base := fun v t => frlat_re (rankN D (j + 1) hj) ((X.g u w hg).pl v).1 ((X.g u w hg).spl _ ((X.g u w hg).pl v).2) (Lc.Lb β)
    Lc.B ((Lc.t β).fr _ ((X.g u w hg).pl v).2) (hfr _ _) ((Lc.t β).fr_lat _ ((X.g u w hg).pl v).2) (Fo.K β).lev.Lb H.Lb_eq t
  lat := H.lat
  chi := H.chi
end Formalism.MainNotions.G.CmpJ.PValIntN
