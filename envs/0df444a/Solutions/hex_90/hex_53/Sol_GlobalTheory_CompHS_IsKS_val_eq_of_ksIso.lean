-- Prove2me | solution 1 for GlobalTheory.CompHS.IsKS.val_eq_of_ksIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:27:51.254403+00:00
-- url     : https://prove2.me/submissions/5efa09ca-55bd-4d50-a1c0-bd1f96354184

import Mathlib
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualNumberEq
import Theorems.hex_fc.hex_37.Thm_GlobalTheory_CompHS_exists_isFrame_dOn
import Theorems.hex_99.hex_0e.Thm_GlobalTheory_CompHS_exists_tanLift
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3a.hex_55.Thm_GlobalTheory_Adelic_le_iff_ptOf_mem
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c0.hex_40.Thm_GlobalTheory_CanonLB_isUnit_jacobian_iff
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_dc.hex_00.Thm_GlobalTheory_CompHS_IsKS_val_eq
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_03.hex_a2.Thm_GlobalTheory_FlagMod_FlagCover_val_eq
import Theorems.hex_60.hex_11.Thm_GlobalTheory_FlagTan_IsDef_val_eq
import Theorems.hex_b2.hex_42.Thm_GlobalTheory_FlagTan_IsTanFrame_isDef
import Theorems.hex_e4.hex_dd.Thm_GlobalTheory_FlagTan_IsVert_isDef
import Theorems.hex_1f.hex_83.Thm_GlobalTheory_FlagTan_KSIso_exists_isTanFrame
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mem
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_14.hex_25.Thm_GlobalTheory_Reg_BorelGroupoid_frBor_groupoid
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.TopForm GlobalTheory.Adelic GlobalTheory.TangentOrigin
open GlobalTheory.FlagTan (IsDef)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)} {X : GlobalTheory.FlagMod.FlagCover Y} {Z : Comp Xo c}
  (M : Modif (str₀ X Z) (U₀ X Z) (GlobalTheory.FlagTan.dimFlag Dw))
namespace GlobalTheory.CompHS
namespace IsKS
theorem _root_.solution
    (hKS : ∀ (K : Type) [Field K] [Algebra c.F K] (y : FrPt Xo c K), GlobalTheory.FlagTan.KSIso (GlobalTheory.FlagTan.psiSet H) y)
    {ω ω' : H0 M.str (LB.div M.K.bundle ((L₀ X Z (GlobalTheory.FlagTan.kap Dw)).pull M.σ)) M.off} (h : IsKS M ω) (h' : IsKS M ω')
    {L : Type} [Field L] (z : Sp L ⟶ M.X) (i : M.K.bundle.ι) (k : X.F.J) (ho : ⊤ ≤ z ⁻¹ᵁ M.off)
    (hi : ⊤ ≤ z ⁻¹ᵁ (LB.div M.K.bundle ((L₀ X Z (GlobalTheory.FlagTan.kap Dw)).pull M.σ)).U (i, flagIdx M _ k)) :
    H0.val (B := LB.div M.K.bundle ((L₀ X Z (GlobalTheory.FlagTan.kap Dw)).pull M.σ)) z (i, flagIdx M _ k) ho hi ω =
      H0.val (B := LB.div M.K.bundle ((L₀ X Z (GlobalTheory.FlagTan.kap Dw)).pull M.σ)) z (i, flagIdx M _ k) ho hi ω' := by
  have hU : ⊤ ≤ (z ≫ M.σ) ⁻¹ᵁ U₀ X Z := fun s _ => by
    have := ho (Set.mem_univ s)
    rw [M.off_eq] at this
    exact this
  have hF : ⊤ ≤ (z ≫ toFlag M) ⁻¹ᵁ flagOpen X := hU
  have hk : ⊤ ≤ (z ≫ toFlag M) ⁻¹ᵁ X.F.U k := fun s _ =>
    (((common₀ X Z).pull M.σ).mem _ _ _).1 (hi (Set.mem_univ s)).2
  obtain ⟨_, hch⟩ := exists_chartFr _ hF
  obtain ⟨Q, hQ⟩ := hch k hk
  have hb := (GlobalTheory.Reg.BorelGroupoid.frBor_groupoid E H Dw l Xo c L).1 Q
  obtain ⟨v, hv⟩ := (hKS L Q).exists_isTanFrame
  have e : z ≫ toFlag M = X.ptY Q := GlobalTheory.FlagMod.FlagCover.eq_ptY hQ.lies
  choose zv hzv hzO using fun b => exists_tanLift M (hv.isDef b) e ho
  have hpi : ptOf z ∈ M.K.bundle.U i := ((le_iff_ptOf_mem z _).1 hi).1
  obtain ⟨V, f, hx, hf⟩ := exists_isFrame_dOn M.str (GlobalTheory.FlagTan.dimFlag Dw) (ptOf z)
  obtain ⟨O, hO, hxO, hOV⟩ := Opens.isBasis_iff_nbhd.1 M.X.isBasis_affineOpens (show ptOf z ∈ V ⊓ M.K.bundle.U i from ⟨hx, hpi⟩)
  have hOV' : O ≤ V := hOV.trans inf_le_left
  have hOi : O ≤ M.K.bundle.U i := hOV.trans inf_le_right
  let g : Fin (GlobalTheory.FlagTan.dimFlag Dw) → Γ(M.X, O) := fun a => resG M.X hOV' (f a)
  have hu : IsUnit (M.K.jacobian i hOi g) := (M.K.isUnit_jacobian_iff i hO hOi g).2 (by
    have := hf.res hO hOV'
    rwa [resForm_dOn] at this)
  have hzO' : ⊤ ≤ z ⁻¹ᵁ O := (le_iff_ptOf_mem z _).2 hxO
  have a := h L Q Q 1 v z zv i k O hOi g hzO' (fun b => hzO b O hzO') hk ho hi hQ hb hv hzv
  have hd : (Matrix.of fun a b => (evalPt (zv (tanOrd Dw b)) O (hzO _ O hzO') (g a)).snd).det ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at a
    exact mul_ne_zero (Units.ne_zero _) (hu.map (evalPt z O hzO')).ne_zero a.symm
  exact IsKS.val_eq M h h' hOi hzO' (hzv := fun b => hzO b O hzO') ho hi hQ hb hv hzv hd
end IsKS
end GlobalTheory.CompHS
