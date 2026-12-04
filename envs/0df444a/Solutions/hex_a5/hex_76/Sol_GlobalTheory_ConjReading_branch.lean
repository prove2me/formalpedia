-- Prove2me | solution 1 for GlobalTheory.ConjReading.branch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:27:54.958834+00:00
-- url     : https://prove2.me/submissions/34b7245a-8871-48ee-8bd7-de1cecb62619

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_ConjModelCast
import Theorems.hex_a3.hex_5d.Thm_GlobalTheory_ConjReading_conj_conj
import Theorems.hex_5c.hex_3d.Thm_GlobalTheory_ConjReading_lab_exists
import Theorems.hex_41.hex_48.Thm_GlobalTheory_ConjReading_labE_conj
import Theorems.hex_27.hex_aa.Thm_GlobalTheory_ConjReading_lab_conj
import Theorems.hex_b1.hex_95.Thm_GlobalTheory_ConjReading_not_good_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_df.hex_eb.Thm_Formalism_IndefR_FWT_embV_spec
import Theorems.hex_e5.hex_eb.Thm_Formalism_IndefR_FWT_res_embLL
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ConjReading
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
open scoped InnerProductSpace
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
namespace GlobalTheory.ConjReading
theorem _root_.solution (ha : AlgTie T) (hp : T.Q.PinField) (hr : ∀ τ, tauE D τ (T.Q.H.rt : D.host.E) = T.Q.H.rt0)
    (σ : D.what₂.LL →+* ℂ) (ρ : D.what₂.Tau) : GoodEmb T.Q.c (res T σ) ↔ labE σ (lab σ ρ) = tauE D ρ := by
  have e0 := res_embLL T ha hp
  have hx : ∀ τ, labLL D τ (T.Q.H.rt : D.host.E) = algebraMap T.Q.c.F D.what₂.LL
      (IntermediateField.inclusion T.Q.c.le (ReciprocityTheory.ChartRestriction.G.Geo.Tor.baseKA T.Q.l).ρ) := fun τ => by
    apply D.what₂.embLL.injective
    have h1 := RingHom.congr_fun (embV_spec (RingHom.id _) D.what₂.embLL rfl τ) (T.Q.H.rt : D.host.E)
    have h2 : GoodEmb T.Q.c (res T D.what₂.embLL) := e0 ▸ T.toCore.good_σ₀
    exact (h1.trans (hr τ)).trans (Eq.symm h2)
  have hb : ∀ σ : D.what₂.LL →+* ℂ, labE σ (lab σ ρ) = tauE D ρ → GoodEmb T.Q.c (res T σ) := fun σ h =>
    (congrArg σ (hx _)).symm.trans ((RingHom.congr_fun h _).trans (hr ρ))
  refine ⟨fun h => ?_, hb σ⟩
  have hs : labE σ (lab σ ρ) = tauE D ρ ∨ labE σ (lab σ ρ) = (starRingEnd ℂ).comp (tauE D ρ) := by
    unfold lab; rw [dif_pos (lab_exists σ ρ)]; exact (lab_exists σ ρ).choose_spec
  refine hs.resolve_right fun h' => not_good_conj T h (hb _ ?_)
  rw [lab_conj, labE_conj, h', conj_conj]
end GlobalTheory.ConjReading
