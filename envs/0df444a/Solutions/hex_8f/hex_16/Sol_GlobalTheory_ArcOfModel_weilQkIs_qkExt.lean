-- Prove2me | solution 1 for GlobalTheory.ArcOfModel.weilQkIs_qkExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:32:12.916832+00:00
-- url     : https://prove2.me/submissions/bdd3ce08-fc34-4b26-8790-afe9edf74490

import Mathlib
import Definitions.hex_03.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnalyticTorusPointBaseEqHolUnifEx
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_8e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValues
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_b4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumOf
import Definitions.hex_5c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcLiftExtensionLargerClosedField
import Definitions.hex_c7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcInTraceArc
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_ArcExt_numHom_qPt
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_61.hex_ad.Thm_GlobalTheory_Ex_GtValues_points_correspond
import Theorems.hex_83.hex_99.Thm_GlobalTheory_Ex_NumD_hom_transport
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_fa.hex_09.Thm_GlobalTheory_Ex_brFam
import Theorems.hex_a4.hex_73.Thm_GlobalTheory_GaugeValues_exists_numOf
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_ValuesExist_exists_gauge
import Theorems.hex_17.hex_cb.Thm_GlobalTheory_ValuesExist_exists_integral_values
import Theorems.hex_c4.hex_77.Thm_GlobalTheory_ValuesExist_exists_numOf
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bd.hex_1e.Thm_GlobalTheory_WeilValues_weil_eq_values
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcOfModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TorusExt ArcExt
open scoped CategoryTheory.Obj
namespace GlobalTheory.ArcOfModel
theorem _root_.solution (hL : Laws) (hL₂ : Laws2) {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] {D : DegPre R} (he : D.PsiEven) (hB : D.TauBimult) {F F' : Type} [Field F] [IsAlgClosed F]
    [Algebra (FractionRing R) F] [Field F'] [IsAlgClosed F'] [Algebra (FractionRing R) F'] (f : F →+* F')
    (hf : f.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F') (k : ℕ) (hk : 1 ≤ k)
    (p p' : QkPt D F k) (z : F) (h : WeilQkIs D F k p p' z) :
    WeilQkIs D F' k (qkExt hB f hf p) (qkExt hB f hf p') (f z) := by
  have hGt := Ex.GtValues.points_correspond
  have hWp := WeilValues.weil_eq_values hGt (Ex.brFam hL hL₂)
  obtain ⟨N, ν, -⟩ := ValuesExist.exists_integral_values hL R D he hB F ⊤ fun _ => trivial
  obtain ⟨J', hg, hJ₀⟩ := exists_gauge f D.P.isLB ν.good
  obtain ⟨N', ν', e₁, hth⟩ := GaugeValues.exists_numOf hL R D he hB F' J' hg ν.th ν.th_gen
  have hJ : ∀ ψ, ν'.J (spMap f ≫ ψ) = ν.J ψ := e₁ ▸ hJ₀
  have G := (hGt R D he hB F N ν).2.2.2.2
  have G' := (hGt R D he hB F' N' ν').2.2.2.2
  obtain ⟨q, hq, -⟩ := (G k).1 p
  obtain ⟨q', hq', -⟩ := (G k).1 p'
  obtain ⟨r, hr, -⟩ := (G' k).1 (qkExt hB f hf p)
  obtain ⟨r', hr', -⟩ := (G' k).1 (qkExt hB f hf p')
  have a := numHom_qPt f hf hB ν ν' hJ hth hq hr
  have a' := numHom_qPt f hf hB ν ν' hJ hth hq' hr'
  rw [hWp R D he hB F' N' ν' k hk _ _ _ _ _ hr hr',
    (Ex.NumD.hom_transport F F' f N N' (numHom f hf ν ν' hJ hth)).2.2.2.1 k q q' r r' a.1 a.2 a'.1 a'.2,
    (hWp R D he hB F N ν k hk _ _ _ _ _ hq hq').1 h]
  rfl
end GlobalTheory.ArcOfModel
