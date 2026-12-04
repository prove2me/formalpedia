-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SerreBpf.eventually_basePointFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:55:20.781568+00:00
-- url     : https://prove2.me/submissions/450926c0-cc65-494e-8259-5adb562bee0f

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_bc.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperplaneTwistGloballyGenerated
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_83.hex_b5.Thm_GlobalTheory_Cartier_Presents_toPic_eq
import Theorems.hex_52.hex_27.Thm_GlobalTheory_Cartier_toPic_apply
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_22.hex_fb.Thm_GlobalTheory_CechPic_cls_tens
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_98.hex_b2.Thm_GlobalTheory_IsAmpleLB_eventually_isGloballyGenerated_twist
import Theorems.hex_5b.hex_68.Thm_GlobalTheory_IsGenerated_exists_fin_succ
import Theorems.hex_f8.hex_67.Thm_GlobalTheory_LB_isFiniteType_toMod
import Theorems.hex_d9.hex_12.Thm_GlobalTheory_QCoh_IsFiniteQC_of_isFiniteType
import Theorems.hex_f2.hex_1f.Thm_GlobalTheory_Twist_epi_map_iff
import Theorems.hex_0b.hex_9d.Thm_GlobalTheory_Twist_nonempty_twistTwistIso
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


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
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SerreBpf
open GlobalTheory.QCoh GlobalTheory.Twist CechPic GlobalTheory.LB
namespace GlobalTheory.CompanionTheory.SerreBpf
theorem _root_.solution (Y : Var ℂ) (i : Fin (Y.N + 1))
    (hi : Y.ι (genericPoint Y.X) ∈ ProjSpace.chart ℂ Y.N i) (Δ : Y.Dv) :
    ∀ᶠ m : ℕ in Filter.atTop, ∃ (L : LB Y.X) (r : L.ι → Y.Fnˣ) (n : ℕ) (b : Fin n → L.Sec),
      L.IsLB ∧ Presents (Δ + m • Y.hyp hi) L r ∧ ⨆ j, nonzeroLocus (b j) = ⊤ := by
  have hA : GlobalTheory.IsAmpleLB Y.O1 := Y.isAmple_projective_O_one
  have hK : (GlobalTheory.Cartier.toLB (-Δ)).IsLB := GlobalTheory.Cartier.isLB_toLB _
  have hL0 : (GlobalTheory.CechPic.dual (GlobalTheory.Cartier.toLB (-Δ))).IsLB := GlobalTheory.CechPic.isLB_dual hK
  haveI := GlobalTheory.LB.isQuasicoherent_toMod hL0
  haveI := GlobalTheory.LB.isFiniteType_toMod hL0
  haveI : GlobalTheory.QCoh.IsFiniteQC (GlobalTheory.LB.toMod (GlobalTheory.CechPic.dual (GlobalTheory.Cartier.toLB (-Δ)))) :=
    GlobalTheory.QCoh.IsFiniteQC.of_isFiniteType
  filter_upwards [hA.eventually_isGloballyGenerated_twist
    (GlobalTheory.LB.toMod (GlobalTheory.CechPic.dual (GlobalTheory.Cartier.toLB (-Δ))))] with m hm
  have hM : (ReciprocityTheory.ChartRestriction.G.Geo.Tor.lbPow Y.O1 m).IsLB :=
    ReciprocityTheory.ChartRestriction.G.Semi.LB.isLB_linComb Y.isLineBundle_twistingSheafOne _ _
  have hN : (GlobalTheory.Cartier.toLB (Δ + m • Y.hyp hi)).IsLB := GlobalTheory.Cartier.isLB_toLB _
  have h1 : GlobalTheory.QCoh.IsGloballyGenerated
      (GlobalTheory.twist (GlobalTheory.twist (GlobalTheory.LB.unitMod Y.X) (GlobalTheory.CechPic.dual (GlobalTheory.Cartier.toLB (-Δ))))
        (ReciprocityTheory.ChartRestriction.G.Geo.Tor.lbPow Y.O1 m)) := by
    haveI : Epi (GlobalTheory.Twist.map (ReciprocityTheory.ChartRestriction.G.Geo.Tor.lbPow Y.O1 m)
        (GlobalTheory.Twist.unitTwistIso (GlobalTheory.CechPic.dual (GlobalTheory.Cartier.toLB (-Δ)))).inv) :=
      (GlobalTheory.Twist.epi_map_iff hM _).2 inferInstance
    exact hm.of_epi (GlobalTheory.Twist.map (ReciprocityTheory.ChartRestriction.G.Geo.Tor.lbPow Y.O1 m)
      (GlobalTheory.Twist.unitTwistIso (GlobalTheory.CechPic.dual (GlobalTheory.Cartier.toLB (-Δ)))).inv)
  have hiso : ReciprocityTheory.ChartRestriction.G.Geo.Tor.LBIso (ReciprocityTheory.ChartRestriction.G.Geo.Tor.lbPow Y.O1 m)
      ((GlobalTheory.Cartier.toLB (Δ + m • Y.hyp hi)).div (GlobalTheory.CechPic.dual (GlobalTheory.Cartier.toLB (-Δ)))) := by
    rw [← GlobalTheory.CechPic.tens_eq_div, ← GlobalTheory.CechPic.cls_eq_iff hM (GlobalTheory.CechPic.isLB_tens hN hK),
      GlobalTheory.CechPic.cls_tens hN hK, GlobalTheory.CechPic.cls_lbPow Y.isLineBundle_twistingSheafOne, ← GlobalTheory.Cartier.toPic_apply,
      ← GlobalTheory.Cartier.toPic_apply, ← (Y.presents_hyp hi).toPic_eq, map_add, map_neg, map_nsmul]
    abel
  obtain ⟨e⟩ := GlobalTheory.Twist.nonempty_twistTwistIso (F := GlobalTheory.LB.unitMod Y.X) hL0 hM hN hiso
  have h2 : GlobalTheory.QCoh.IsGloballyGenerated (GlobalTheory.LB.toMod (GlobalTheory.Cartier.toLB (Δ + m • Y.hyp hi))) :=
    (GlobalTheory.QCoh.isGloballyGenerated_iff_of_iso (e ≪≫ GlobalTheory.Twist.unitTwistIso _)).1 h1
  obtain ⟨n, s, hs⟩ := ((GlobalTheory.isGloballyGenerated_toMod_iff hN).1 h2).exists_fin_succ
  exact ⟨_, _, n + 1, s, hN, GlobalTheory.Cartier.presents_toLB _, hs⟩
end GlobalTheory.CompanionTheory.SerreBpf
