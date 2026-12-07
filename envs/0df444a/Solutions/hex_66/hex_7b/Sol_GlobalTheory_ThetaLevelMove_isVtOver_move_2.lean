-- Prove2me | solution 2 for GlobalTheory.ThetaLevelMove.isVtOver_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:30:18.289485+00:00
-- url     : https://prove2.me/submissions/3df31e7d-dd70-49d0-9db6-6256c4c939b6

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_b2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueUnderLevelMove
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_52.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ActLevFullLevelGroupFramedPointsStatement
import Definitions.hex_8f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemThetaSeries
import Theorems.hex_11.hex_7e.Thm_GlobalTheory_ThetaLevelMove_exists_isVtOver
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_f6.hex_ec.Thm_GlobalTheory_AbLaw_FromCube_kerPow
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_45.hex_e3.Thm_GlobalTheory_TranslMove_pt_pow_eq_one
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff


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
open GlobalTheory GlobalTheory.ThetaLevelMove
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.TranslMove GlobalTheory.VVRank GlobalTheory.ShortValMove
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ThetaLevelMove
theorem _root_.solution (hLaw : Laws) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {S : Type} [CommRing S] {ρ : Xo.X ⟶ Xo.X}
    {ν : SABMap Xo.univ.t Xo.univ.t ρ} {x x' : Sp S ⟶ Xo.X} {pm : Gx x ⟶ Gx x'}
    {w : LB.Iso Xo.univ.t.PP.L (Xo.univ.t.PP.L.pull ν.cm.F)}
    (h₁ : pm ≫ (fst (Over.mk x') Xo.univ.t.G).left = (fst (Over.mk x) Xo.univ.t.G).left)
    (h₂ : pm ≫ (snd (Over.mk x') Xo.univ.t.G).left = (snd (Over.mk x) Xo.univ.t.G).left ≫ ν.φ) (hw : CubIso ν w)
    {s : LB.Sec (PPx x)} {s' : LB.Sec (PPx x')} (hs : SecRel (T := Over.mk x) (T₀ := Over.mk x') w pm s' s) (N : ℕ)
    {ok' : (ptO Xo x' ⟶ Xo.univ.t.G) → Prop} {ok : (ptO Xo x ⟶ Xo.univ.t.G) → Prop}
    {t' : ptO Xo x' ⟶ Xo.univ.t.G} {t : ptO Xo x ⟶ Xo.univ.t.G}
    (ht : ∀ q : ptO Xo x' ⟶ Xo.univ.t.G, q ^ N = t' → ok' q →
      ∃ p : ptO Xo x ⟶ Xo.univ.t.G, q.left = p.left ≫ ν.φ ∧ p ^ N = t ∧ ok p)
    {F' : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((N : ℤ) ^ 2) (ptO Xo x'))}
    (hF : IsVtOver Xo.univ.t.G Xo.univ.t.PP N ok' s' t' F') :
    ∃ F : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((N : ℤ) ^ 2) (ptO Xo x)),
      IsVtOver Xo.univ.t.G Xo.univ.t.PP N ok s t F ∧ SecRel (T := ptO Xo x) (T₀ := ptO Xo x') w pm F' F := by
  have := UnivPol.isLocallyNoetherian Xo
  have hρ := (maps_iff w _ (fun _ => eSec Xo.univ.t.G) _ Xo.univ.t.PP.rig Xo.univ.t.PP.rig ν.cm.e _
    (rigPull_le ν.cm.F ν.cm.e ν.cm.e_comm Xo.univ.t.PP.L) (fun _ => rfl)).1 hw.2.1
  exact exists_isVtOver ν.cart (T := ptO Xo x) (T₀ := ptO Xo x') (τ := 𝟙 (Sp S)) hw.1
    (h₁.trans (Category.comp_id _).symm) h₂ ν.cm.e_comm hρ N
    (fun θ => pt_pow_eq_one hLaw.kerPow (UnivPol.pol Xo) (N ^ 2) (Nat.cast_pow N 2).symm θ) hs
    (fun q hq oq => (ht q hq oq).imp fun p hp => ⟨(Category.id_comp _).trans hp.1, hp.2⟩) hF
end GlobalTheory.ThetaLevelMove
