-- Prove2me | solution 1 for GlobalTheory.LinkRel.ee_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:56:13.20484+00:00
-- url     : https://prove2.me/submissions/65800e4d-7300-4d18-9e5a-6c2957dfb374

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_b0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsLawOfOfMatch
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RosIdSt
import Definitions.hex_09.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPref
import Theorems.hex_cc.hex_99.Thm_GlobalTheory_LinkRel_exists_pref
import Theorems.hex_5f.hex_73.Thm_GlobalTheory_LinkRel_val_pref
import Theorems.hex_65.hex_2f.Thm_GlobalTheory_LinkRel_mem_frame
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_FrameBiextId_jQ_psJet
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp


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
theorem _root_.solution (hz : ∀ m, Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetAug : Jet V (Fin 1 × Fin d) m →ₐ[V] V) ≫ xT m = 1)
    (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j) {eT : ∀ m, FrTyG t (𝟙 (Sp V)) d xT m} {ε : PS V 2 d}
    (hε : IsEps t xT eT j ε) {n m : ℕ} {y : (jOG (𝟙 (Sp V)) d m n).left} {J} (hJ : Pref t.PP.L j y J)
    (u v : Q V d n) : VV m y (E2 ε u v) = (ee xT eT y J u v).val := by
  have hfun : ((eT m).s (fun _ => j)).val = ((Sp (Jet V (Fin 2 × Fin d) m)).presheaf.map (homOfLE (le_top :
      LB.wchart t.PP.L (cφG t ![jptG t (𝟙 (Sp V)) d xT m (0 : Fin 2), jptG t (𝟙 (Sp V)) d xT m (1 : Fin 2)])
      (fun _ => j) ≤ ⊤)).op).hom (toΓ _ (psJet m ε)) := by
    refine fn_ext fun w hw => ?_
    obtain ⟨I, hI⟩ := exists_pref t.PP.L j t.PP.isLB (Z := Sp (Jet V (Fin 2 × Fin d) m)) w
    exact (val_pref hI (eT m) (𝟙 _) hw).symm.trans ((hε m w I hI.1
      (fun k => hI.2 _ (Set.mem_iInter.1 hw k))).trans (gs_res (𝟙 _) w le_top hw _).symm)
  have hm := mem_frame hz hj m ((Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jQ m ![u, v])).left y)
  refine Eq.symm ((val_pref hJ (eT m) _ hm).trans ((congrArg _ hfun).trans ((gs_res _ y le_top hm _).trans ?_)))
  rw [VV, E2, ← jQ_psJet]
  refine Eq.trans ?_ (cst_comp (𝟙 _) (jQ m ![u, v] : Jet V (Fin 2 × Fin d) m →+* Jet V (Fin n × Fin d) m) y _)
  rw [Category.id_comp]; rfl
end GlobalTheory.LinkRel
