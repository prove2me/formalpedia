-- Prove2me | solution 2 for GlobalTheory.Mem.R3.Res.range_w0C_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:48:22.137713+00:00
-- url     : https://prove2.me/submissions/f777930f-9321-4067-bf3c-9f9157ef05a2

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_42.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRangeFamily
import Definitions.hex_a9.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OrZeroOf
import Definitions.hex_49.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RestrictedCharacterDataValid
import Definitions.hex_41.hex_1d.Def_Formalism_LocalToGlobal_IndefiniteReal_PackageFromPrimitiveStatements
import Definitions.hex_ab.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_VolumeLeOfTrivialFirstPair
import Theorems.hex_0f.hex_fb.Thm_GlobalTheory_Mem_R3_Res_volume_le_of_trivial_first_pair
import Theorems.hex_0a.hex_ed.Thm_GlobalTheory_Mem_R3_Res_exists_crd
import Theorems.hex_2e.hex_4c.Thm_Formalism_IndefR_CxPass_upper_level_lift_at_lower_type
import Theorems.hex_b2.hex_38.Thm_Formalism_IndefR_Cx_CxData_tC_eq
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Res
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.CxPass Formalism.IndefR.CxPass.LevelOperators
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3} {P0 : Subgroup G} {ψ0 : P0 →* Kˣ}
  {P1 : Subgroup G} {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs)}
  {Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs)} {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3} {s : ℕ}
namespace GlobalTheory.Mem.R3.Res
theorem _root_.solution (hok : A3.fam3.Ok3 s) (hK : X.KFormL) (hJ : X.JIsoL (cvOf3 A3 P0 ψ0 P1 ψ1)) (hRZ : X.RatZ)
    {gW : ∀ j, Representation ℂ G (X.W j)} (hU : LiftActionUnitary X gW) (hG : LiftGroupEquivariance A3 X gW)
    (hL0 : LevelTypeOfLifts A3 X (P1 := P1) (ψ1 := ψ1) (Dc := Dc) (Sp := Sp) (Zsc := Zsc) gW false P0 ψ0)
    (hA : X.ThmAop false) (hW : X.PartsW false) (hp : ∀ j t p v, 0 < X.lam j t p v) (j : Fin m) (t : T) :
    LinearMap.range (X.w0C false j) ≤ LinearMap.range (X.tC (crdOf3 A3 ⊥ 1 P1 ψ1 Dc Sp Zsc) false j t) := by
  have hup := upper_level_lift_at_lower_type hok hK hJ hU hG hL0 j t
  refine (hW j).2.ge.trans (iSup_le fun p w hw => ?_)
  obtain ⟨c, hc⟩ := exists_crd (Dc := Dc) (Sp := Sp) (Zsc := Zsc) hok hK (fun j t x y => hJ j t x y) hRZ hU hG j t w
    (volume_le_of_trivial_first_pair hok hK hJ hU hG j t (hup ⟨w, hw.2, rfl⟩))
  have hl : ((X.lam j t p A3.fam3.base3.v0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hp j t p _).ne'
  have h1 : X.tC (crdOf3 A3 ⊥ 1 P1 ψ1 Dc Sp Zsc) false j t c = ((X.lam j t p A3.fam3.base3.v0 : ℝ) : ℂ) • w :=
    (X.tC_eq _ false j t c).trans ((congrArg (X.θ' j t) hc).trans (hA j t p w hw))
  refine ⟨((X.lam j t p A3.fam3.base3.v0 : ℝ) : ℂ)⁻¹ • c, (map_smul _ _ _).trans ?_⟩
  rw [h1, smul_smul, inv_mul_cancel₀ hl, one_smul]
end GlobalTheory.Mem.R3.Res
