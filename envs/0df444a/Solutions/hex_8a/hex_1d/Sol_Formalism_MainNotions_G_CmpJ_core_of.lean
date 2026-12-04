-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.core_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:20:54.951858+00:00
-- url     : https://prove2.me/submissions/aeddc62f-8f86-41af-bffb-5d2460af17af

import Definitions.hex_f8.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocGoodLocJ
import Definitions.hex_1c.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocCore
import Theorems.hex_3e.hex_37.Thm_Formalism_MainNotions_G_CmpJ_locHyp_locJ
import Theorems.hex_a7.hex_5a.Thm_Formalism_MainNotions_G_CmpJ_comp_locJ
import Theorems.hex_98.hex_10.Thm_Formalism_MainNotions_G_CmpJ_gam_locJ
import Theorems.hex_7f.hex_9d.Thm_Formalism_MainNotions_G_CmpJ_chi_locJ
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_e4.hex_3a.Thm_Formalism_MainNotions_G_CmpJ_locGood_locJ
import Theorems.hex_5e.hex_58.Thm_Formalism_MainNotions_G_CmpJ_locInt_locJ
import Theorems.hex_f9.hex_86.Thm_Formalism_MainNotions_G_CmpJ_locJ_UJ
import Theorems.hex_67.hex_1e.Thm_Formalism_MainNotions_G_CmpJ_locJ_actB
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D} {u : D.what₂.Word} {w : D.what₂.places.Pl}
  {hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w hg)} {Lv : Levels Fl} {i : ℕ}
  (hi : i + 1 ≤ D.R.m) {cmp : Type} [Fintype cmp] {em : cmp → Lv.compS i}
  {Lb : Submodule (𝓞 D.host.E) (Fin (D.sp.X (i + 1)).rank → D.host.E)}
  {Uloc : ∀ v : HeightOneSpectrum (𝓞 D.host.F),
    Subgroup (GL (Fin (D.sp.X (i + 1)).rank) (D.host.E ⊗[D.host.F] v.adicCompletion D.host.F))}
  {ψ : awayG D.sp.cm.sig (D.sp.X (i + 1)).gram Uloc (D.what₂.places.resChar w) →* (D.gat u w hg).Oˣ}
  {eps : UJ (D.sp.cm.sig : D.host.E →+* D.host.E) (D.sp.X (i + 1)).gram →* (D.gat u w hg).Oˣ}
  (t : GChartTie (X.g u w hg) Lv i em (D.sp.X (i + 1)).gram Lb Uloc ψ eps)
  (B : GL (Fin (D.sp.X (i + 1)).rank) D.host.E)
variable {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))}
  (S : StepLevel D.host.F D.host.E (sigD D) (gramN D (i + 1) hi) T D.R.f bad)
variable {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P)
attribute [instance] LocIn.fin
variable {M}
set_option maxHeartbeats 8000000
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution {Fo : FormsIn M (i + 1) hi} {Lc : LocIn X u w hg Lv i Fo.Ch}
    {pos : (Σ v : Fin (Fl.Pj (i + 1)).nV, Fin ((Fl.Pj (i + 1)).n' v)) ≃ D.what₂.Tau}
    {e : D.what₂.LL →+* (D.gat u w hg).Kf} {β : Fo.Ch} (H : LocTies hi Fo Lc pos e β) :
    (stepInOf hi Fo Lc pos).Core e β where
  good := locGood_locJ hi (Lc.t β) Lc.B
  int := locInt_locJ hi (Lc.t β) Lc.B
  hypP := locHyp_locJ hi (Lc.t β) Lc.B (Fo.K β).lev H.sameU H.frRat H.hypT
  bad_p := H.bad_p
  comp := comp_locJ hi (Lc.t β) Lc.B (Fo.K β).lev H.sameU
  gam := gam_locJ hi (Lc.t β) Lc.B (Fo.K β).lev H.sameU
  gamU := locJ_UJ hi (Lc.t β) Lc.B
  std := H.std
  actB := locJ_actB hi (Lc.t β) Lc.B H.frRat
  pos_emb := H.pos_emb
  wt := H.wt
  chi := chi_locJ hi (Lc.t β) Lc.B (Fo.K β).lev e rfl H.psi
  chiRat := H.chiRat
  chRat := H.chRat
end Formalism.MainNotions.G.CmpJ
