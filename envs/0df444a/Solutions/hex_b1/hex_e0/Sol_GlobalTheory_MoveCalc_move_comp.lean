-- Prove2me | solution 1 for GlobalTheory.MoveCalc.move_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:08:08.645385+00:00
-- url     : https://prove2.me/submissions/f249e481-f599-4713-b5e0-0948ee471fda

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_af.hex_9d.Thm_GlobalTheory_MoveCalc_cubIso_iff
import Theorems.hex_6b.hex_8f.Thm_GlobalTheory_MoveCalc_frMove_iff_carry
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_a0.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pmaps_comp
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MoveCalc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.MoveCalc
theorem _root_.solution (ρ ρ' : Xo.X ⟶ Xo.X) (ν : SABMap Xo.univ.t Xo.univ.t ρ) (ν' : SABMap Xo.univ.t Xo.univ.t ρ') :
    ∃ κ : SABMap Xo.univ.t Xo.univ.t (ρ ≫ ρ'), κ.φ = ν.φ ≫ ν'.φ ∧
      ∀ (S : Type) [CommRing S] [Algebra c.F S] (y y' y'' : FrPt Xo c S),
        FrMove ρ ν y y' → FrMove ρ' ν' y' y'' → FrMove (ρ ≫ ρ') κ y y'' := by
  let n : CubeMap Xo.univ.t.G Xo.univ.t.G :=
    { F := ν.cm.F ≫ ν'.cm.F, F3 := ν.cm.F3 ≫ ν'.cm.F3, e := ν.cm.e ≫ ν'.cm.e
      e_comm := by rw [← Category.assoc, ν.cm.e_comm, Category.assoc, ν'.cm.e_comm, Category.assoc]
      psum_comm := fun I => by
        rw [← Category.assoc, ν.cm.psum_comm, Category.assoc, ν'.cm.psum_comm, Category.assoc] }
  let κ : SABMap Xo.univ.t Xo.univ.t (ρ ≫ ρ') :=
    ⟨n, ν.cart.comp ν'.cart, by
      show ν.cm.e ≫ ν'.cm.e = ρ ≫ ρ'
      rw [ν.base, ν'.base], fun a => by
      show _ ≫ ν.cm.F ≫ ν'.cm.F = (ν.cm.F ≫ ν'.cm.F) ≫ _
      rw [← Category.assoc, ν.act, Category.assoc, ν'.act, Category.assoc],
      pullCubComp _ _ _ _ _ _ ν'.cm ν.cm n _ _ _ _ _ _ rfl rfl rfl ν'.lin ν.lin⟩
  refine ⟨κ, rfl, fun S _ _ y y' y'' h h' => ?_⟩
  obtain ⟨hx, hu, pm, w, hf, hs, hw, hc⟩ := frMove_iff_carry.1 h
  obtain ⟨hx', hu', pm', w', hf', hs', hw', hc'⟩ := frMove_iff_carry.1 h'
  obtain ⟨g, r, q⟩ := (cubIso_iff ν w).1 hw
  obtain ⟨g', r', q'⟩ := (cubIso_iff ν' w').1 hw'
  have hL := Xo.univ.t.PP.isLB
  obtain ⟨w'', T⟩ := exists_comp hL w' w g' g hL hL
  refine frMove_iff_carry.2 ⟨by rw [hx', hx, Category.assoc], fun τ i => ?_, pm ≫ pm', w'', ?_, ?_,
    (cubIso_iff κ w'').2 ⟨T.pgen_comp hL g' g, T.pmaps_comp hL (fun _ => ν.cm.e_comm) r' r,
      T.pmaps_comp hL (fun I => ν.cm.psum_comm I.down) q' q⟩, Carry.comp hL T hs hc hc'⟩
  · rw [hu', hu, Category.assoc]
  · rw [Category.assoc, hf', hf]
  · rw [Category.assoc, hs', ← Category.assoc, hs, Category.assoc]
end GlobalTheory.MoveCalc
