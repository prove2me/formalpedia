-- Prove2me | solution 1 for PositivityTheory.HtPt.Twhopf.level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:07:37.380157+00:00
-- url     : https://prove2.me/submissions/50165be8-c244-4aa6-a460-e0f4af82819b

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_04.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFinitePartMulConstant
import Definitions.hex_78.hex_a2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfSec
import Definitions.hex_7e.hex_b4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfDiv
import Definitions.hex_0d.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfFin
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
import Definitions.hex_41.hex_aa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfMain
import Theorems.hex_16.hex_dd.Thm_PositivityTheory_HtPt_Twhopf_btOrder_eq_top
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_95.hex_99.Thm_PositivityTheory_HtPt_Htat_HopfOrderEqTop_btOrder_eq_top
import Theorems.hex_35.hex_57.Thm_PositivityTheory_HtPt_Twhopf_finite_part
import Theorems.hex_94.hex_3d.Thm_PositivityTheory_HtPt_Twhopf_finite_sub
import Theorems.hex_c8.hex_56.Thm_PositivityTheory_HtPt_Twhopf_ind_hopf
import Theorems.hex_c1.hex_9a.Thm_PositivityTheory_HtPt_Twhopf_mem_iff_section
import Theorems.hex_9c.hex_7d.Thm_PositivityTheory_HtPt_Twhopf_mem_order
import Theorems.hex_a8.hex_49.Thm_PositivityTheory_HtPt_Twhopf_reg_iff
import Theorems.hex_86.hex_4e.Thm_PositivityTheory_HtPt_Twhopf_res_ind
import Theorems.hex_01.hex_bb.Thm_PositivityTheory_HtPt_Twhopf_sub_order
import Theorems.hex_a7.hex_1c.Thm_PositivityTheory_HtPt_Unc_reg_iff
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twhopf
namespace PositivityTheory.HtPt.Twhopf
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [HenselianLocalRing R]
    (hR : ∀ P : Ideal R, P.IsPrime → P = ⊥ ∨ P = IsLocalRing.maximalIdeal R) {T : Type} [CommGroup T] [Finite T]
    (Γ : QFGroup R T) : ∃ (U : Γ.G.left.Opens) (H : Subgroup T), Γ.IsFinOpenSub U ∧
      (∀ g : Γ.G.left, Γ.G.hom g = IsLocalRing.closedPoint R → g ∈ U) ∧ (∀ t, t ∈ H ↔ ∀ z, (Γ.pt t).left z ∈ U) ∧
      IsHopfOrder (Γ.btOrder ⊤) ∧ IsHopfOrder (resOrder H.subtype (Γ.btOrder ⊤)) ∧
      Γ.btOrder ⊤ = indOrder H.subtype (resOrder H.subtype (Γ.btOrder ⊤)) ∧
      ∀ t, t ∈ H ↔ ∃ σ : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ Γ.G, toUnit (genPt R) ≫ σ = Γ.pt t := by
  have := Γ.quasiFinite
  have := Γ.separated
  have := Γ.quasiCompact
  have := Γ.finPres
  obtain ⟨U, hUf, hUc⟩ := finite_part R Γ.G.left Γ.G.hom
  have hsub := finite_sub R T Γ U hUf hUc
  have htop := btOrder_eq_top hR Γ U hUc
  obtain ⟨H, A, hH, hA, hAf⟩ := sub_order R T Γ U hsub
  have key : Γ.btOrder U = indOrder H.subtype A := by
    ext f
    rw [mem_order R T Γ U f]
    constructor
    · intro hf t
      obtain ⟨s, hs⟩ := (reg_iff R T Γ U _).1 (hf t)
      exact (hAf _).2 ⟨s, fun t' h => hs t' h⟩
    · intro hf t
      refine (reg_iff R T Γ U _).2 ?_
      obtain ⟨s, hs⟩ := (hAf _).1 (hf t)
      exact ⟨s, fun t' h => hs ⟨t', (hH t').2 h⟩ h⟩
  have hres := res_ind H A hA
  refine ⟨U, H, hsub, hUc, fun t => (hH t).trans ⟨fun h z => h (Set.mem_univ z), fun h z _ => h z⟩, ?_, ?_, ?_,
    fun t => (hH t).trans (mem_iff_section R T Γ U hUf hUc t)⟩
  · rw [← htop, key]
    exact ind_hopf R T H H.subtype H.subtype_injective A hA
  · rw [← htop, key, hres]
    exact hA
  · rw [← htop, key, hres]
end PositivityTheory.HtPt.Twhopf
