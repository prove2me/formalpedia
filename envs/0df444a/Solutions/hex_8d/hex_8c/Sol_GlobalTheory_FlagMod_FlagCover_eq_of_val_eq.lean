-- Prove2me | solution 1 for GlobalTheory.FlagMod.FlagCover.eq_of_val_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:32:26.771358+00:00
-- url     : https://prove2.me/submissions/dcfaf0da-7bfd-4c9f-9ff5-0150b7dfd56f

import Mathlib
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfComp
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
import Theorems.hex_a3.hex_2b.Thm_GlobalTheory_FlagMod_FlagCover_val_chartFr
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_29.hex_92.Thm_GlobalTheory_AbLaw_SecBC_sec_ext
import Theorems.hex_2d.hex_ce.Thm_GlobalTheory_AbLaw_Seesaw_sec_ext
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_fd.hex_d7.Thm_GlobalTheory_AmpleLocal_sec_ext
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_34.hex_02.Thm_GlobalTheory_FlagMod_spMap_ev_top
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ec.hex_d1.Thm_GlobalTheory_Frames_NonzeroGenerates_sec_ext
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_32.hex_d0.Thm_GlobalTheory_Reg_TieUniq_sec_ext
import Theorems.hex_ce.hex_57.Thm_GlobalTheory_SecGlue_sec_ext
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AllWt (secZ Weight exOf Psi)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
open GlobalTheory.FlagMod.FlagCover
variable (X : FlagCover Y) {S S' : Type} [CommRing S] [Algebra c.F S] [CommRing S'] [Algebra c.F S']
variable {X} {e : Ix Dw → ℤ}
namespace GlobalTheory.FlagMod.FlagCover
theorem _root_.solution {s s' : X.SecO e}
    (h : ∀ (S : Type) [CommRing S] [Algebra c.F S] (P : FrPt Xo c S), val s P = val s' P) : s = s' := by
  refine TieUniq.sec_ext fun j => ext_ev fun S _ w hw => ?_
  obtain ⟨k, rfl⟩ : ∃ k, j = fun _ => k := ⟨j PUnit.unit, rfl⟩
  letI : Algebra c.F S :=
    ((ev (w ≫ pullback.snd X.π Y.j ≫ pullback.snd _ _) ⊤ le_top).comp (toΓ c.F)).toAlgebra
  have hz : ⊤ ≤ (w ≫ X.inc) ⁻¹ᵁ X.F.U k := fun p hp => mem_pull.1 (hw hp)
  obtain ⟨Q, hQ, ew⟩ := X.exists_chartFr w (spMap_ev_top _).symm k hz
  have key : ∀ (w : Sp S ⟶ X.Yo) (_ : X.pt Q = w) (hz : ⊤ ≤ (w ≫ X.inc) ⁻¹ᵁ X.F.U k),
      X.F.ChartFr k (w ≫ X.inc) hz Q → coef s k w hz = coef s' k w hz := by
    rintro _ rfl hz hQ
    exact (val_chartFr s hQ).symm.trans ((h S Q).trans (val_chartFr s' hQ))
  exact key w ew hz hQ
end GlobalTheory.FlagMod.FlagCover
