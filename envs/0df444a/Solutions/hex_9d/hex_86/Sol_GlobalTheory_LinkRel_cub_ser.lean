-- Prove2me | solution 1 for GlobalTheory.LinkRel.cub_ser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:24:01.05793+00:00
-- url     : https://prove2.me/submissions/2383bd7d-f58f-4b05-b37a-9c889a9d9bf1

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_b0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsLawOfOfMatch
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RosIdSt
import Definitions.hex_09.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPref
import Theorems.hex_a7.hex_b2.Thm_GlobalTheory_LinkRel_val_fnVal
import Theorems.hex_3e.hex_10.Thm_GlobalTheory_LinkRel_psJet_eq
import Theorems.hex_0b.hex_8d.Thm_GlobalTheory_LinkRel_rep_PP
import Theorems.hex_0e.hex_d2.Thm_GlobalTheory_FrameBiextId_formalSeriesValueAtThreePoints_eq_ev
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open ReciprocityTheory.ChartRestriction.G.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun GlobalTheory.FrameBiextId
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LinkRel
variable {V : Type} [CommRing V]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {t : SAB H (Sp V)} {d : ℕ}
  {xT : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {j : t.PP.L.ι}
namespace GlobalTheory.LinkRel
theorem _root_.solution {x : JetSer.Fam t.G (Fin d)} (hM : Match (oneCol d) xT x) {f : PS V 3 d}
    (hf : JetSer.IsSer3 x _ (t.cub.t.s (fun _ => j)).val f) {n m : ℕ} {y : (jOG (𝟙 (Sp V)) d m n).left} {J}
    (hJ : Pref t.PP.L j y J) (u v w : Q V d n) :
    VV m y (E3 f u v w) = (cubV t.cub y J (PP m xT u) (PP m xT v) (PP m xT w)).val := by
  have h := hf n _ _ _ _ _ _ (rep_PP hM u) (rep_PP hM v) (rep_PP hM w) m
  have e : (lift (LinkLaw.toAt _ ≫ PP m xT u) (lift (LinkLaw.toAt _ ≫ PP m xT v) (LinkLaw.toAt _ ≫ PP m xT w))).left =
      (lift (PP m xT u) (lift (PP m xT v) (PP m xT w))).left := by
    rw [← comp_lift, ← comp_lift]
    exact Category.id_comp _
  replace h := (congrArg (fun r : Sp (Jet V (Fin n × Fin d) m) ⟶ _ =>
    ⊤ ≤ r ⁻¹ᵁ _ ∧ JetSer.fnVal r _ _ = JetSer.toJet m _) e).mp h
  refine Eq.trans ?_ (val_fnVal (φ := thφ t.G (x3 t.G)) (ε := thε) hJ t.cub.t _ h.1).symm
  rw [VV, formalSeriesValueAtThreePoints_eq_ev, psJet_eq]
  exact congrArg _ h.2.symm
end GlobalTheory.LinkRel
