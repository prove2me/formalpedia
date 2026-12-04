-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.chi_locJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:03:53.612474+00:00
-- url     : https://prove2.me/submissions/632be376-f270-460b-8bf7-51344d36a2d8

import Definitions.hex_f8.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocGoodLocJ
import Definitions.hex_1c.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocCore
import Theorems.hex_1c.hex_48.Thm_Formalism_MainNotions_G_CmpJ_gam_away
import Theorems.hex_e1.hex_14.Thm_Formalism_MainNotions_G_CmpJ_gam_re
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5b.hex_db.Thm_Formalism_L2_G_LocGood_exists_pl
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
set_option maxHeartbeats 4000000
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (e : D.what₂.LL →+* (D.gat u w hg).Kf) (heps : eps = 1) (hψ : UnitCharacterChartCompatibility hi S e ψ)
    (c : cmp) (γ : ((gatCh (gatJ Lv (i + 1)) em).lev c).Γ) (κ : S.U) (hκ : (locJ hi t B).IsAway c γ κ.1) :
    ∃ r : D.what₂.LL, D.what₂.embLL r = (S.chi κ : ℂ) ∧
      algebraMap (D.gat u w hg).O (D.gat u w hg).Kf ((((gatCh (gatJ Lv (i + 1)) em).lev c).χ γ : (D.gat u w hg).Oˣ) :
        (D.gat u w hg).O) * e r = 1 := by
  have h0 : ((gatCh (gatJ Lv (i + 1)) em).lev c).χ γ = ψ ⟨_, gam_away t c γ⟩ := by
    have h1 := t.chi_eq c γ ⟨_, gam_away t c γ⟩ rfl
    have he : eps (t.gamI c γ) = 1 := (DFunLike.congr_fun heps (t.gamI c γ)).trans (MonoidHom.one_apply _)
    rw [he, mul_one] at h1
    exact h1
  rw [h0]
  refine hψ ⟨_, gam_away t c γ⟩ κ (fun v hv => ?_) (fun w' hw' => ?_)
  · obtain ⟨v', rfl⟩ := LocGood.exists_pl (locJ hi t B) v hv
    exact hκ.1 v'
  · rw [hκ.2 w' hw', gam_re hi t B c γ]
end Formalism.MainNotions.G.CmpJ
