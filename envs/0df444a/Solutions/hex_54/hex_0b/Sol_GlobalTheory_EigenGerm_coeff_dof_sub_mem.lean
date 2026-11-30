-- Prove2me | solution 1 for GlobalTheory.EigenGerm.coeff_dof_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:53:56.317212+00:00
-- url     : https://prove2.me/submissions/53ae909c-3b1e-498f-9707-0b7e1d9f6089

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_e0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SubstMapAlgebraMap
import Definitions.hex_1d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InvariantDerivAlongEndo
import Definitions.hex_72.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MapDofIterate
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGoodConst
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_11.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffDofSubMem
import Theorems.hex_ea.hex_50.Thm_GlobalTheory_EigenGerm_dof_ev_eq_zero
import Theorems.hex_88.hex_45.Thm_GlobalTheory_EigenGerm_dLin_map
import Theorems.hex_d3.hex_aa.Thm_GlobalTheory_InvDerMap_map_Dof
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_3c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_TB_GE_dof_C
import Theorems.hex_03.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_TB_GE_dof_C_mul
import Theorems.hex_62.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_TB_GE_dof_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Chart ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.JetSer
open ReciprocityTheory.ChartRestriction.G.Out (scal resTop)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom isGrpPullback_pullback)
open ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EigenGerm
variable {d : ℕ} {𝒪 : Type} [CommRing 𝒪] [StarRing 𝒪]
namespace GlobalTheory.EigenGerm
theorem _root_.solution {V O F : Type} [CommRing V] [CommRing O] [CommRing F] [Algebra ℚ F] [Algebra V F]
    (β : V →+* O) (io : O →+* F) (hio : Function.Injective io) (hβ : io.comp β = algebraMap V F) (I : Ideal O)
    (B : FB V d 𝒪) (a : 𝒪) (e : Fin d → O) (α yy : O) (hα : α ∈ I)
    (he : (dAct F B a).mulVec (fun i => io (e i)) = io α • fun i => io (e i)) (S : PS O 1 d)
    (hS : Dof (fun i => MvPowerSeries.map ((Ideal.Quotient.mk I).comp β) (B.G.F i))
        (fun i => Ideal.Quotient.mk I (e i)) (MvPowerSeries.map (Ideal.Quotient.mk I) S) =
      C (Ideal.Quotient.mk I yy) * MvPowerSeries.map (Ideal.Quotient.mk I) S)
    (r : PS V 1 d) (κ : V) (k : ℕ) (f : PS F 1 d)
    (hf : f = C (algebraMap V F κ) * MvPowerSeries.map io S *
      MvPowerSeries.map (algebraMap V F) (ev (n := 1) ![B.A.act a] r) ^ k) (mo) :
    ∃ x ∈ I, coeff mo (Dof (B.FK F) (fun i => io (e i)) f - C (io yy) * f) = io x := by
  let q := Ideal.Quotient.mk I
  let fO : PS O 1 d := C (β κ) * S * MvPowerSeries.map β (ev (n := 1) ![B.A.act a] r) ^ k
  have mm : ∀ {n : ℕ} {T : Type} [CommRing T] (ga : O →+* T) (g : PS V n d),
      MvPowerSeries.map ga (MvPowerSeries.map β g) = MvPowerSeries.map (ga.comp β) g := fun ga g => by
    ext m; simp
  have h₁ : f = MvPowerSeries.map io fO := by
    rw [hf, map_mul, map_mul, map_pow, mm, hβ, MvPowerSeries.map_C, ← hβ]; rfl
  have h₂ : Dof (B.FK F) (fun i => io (e i)) f - C (io yy) * f =
      MvPowerSeries.map io (Dof (fun i => MvPowerSeries.map β (B.G.F i)) e fO - C yy * fO) := by
    rw [map_sub, map_mul, InvDerMap.map_Dof, MvPowerSeries.map_C, ← h₁]
    simp only [mm, hβ]
    rfl
  refine ⟨coeff mo (Dof (fun i => MvPowerSeries.map β (B.G.F i)) e fO - C yy * fO), ?_, by rw [h₂, coeff_map]⟩
  have hO : ((dLin (B.A.act a)).map β).mulVec e = α • e := by
    funext i
    apply hio
    have := congrFun he i
    have e₁ : dAct F B a = ((dLin (B.A.act a)).map β).map io := by
      rw [Matrix.map_map, ← RingHom.coe_comp, hβ, ← dLin_map]; rfl
    rw [e₁] at this
    rw [RingHom.map_mulVec]
    exact this.trans (map_mul io _ _).symm
  have h₃ : Dof (fun i => MvPowerSeries.map (q.comp β) (B.G.F i)) (fun i => q (e i))
      (MvPowerSeries.map (q.comp β) (ev (n := 1) ![B.A.act a] r)) = 0 := by
    rw [FBMap.map_ev1 _ (B.A.const a)]
    refine dof_ev_eq_zero (FBMap.mapFB (q.comp β) B) a _ ?_ _
    show (dLin (fun i => MvPowerSeries.map (q.comp β) (B.A.act a i) : Pt (O ⧸ I) 1 d)).mulVec _ = 0
    rw [dLin_map]
    funext i
    have := congrArg q (congrFun hO i)
    rw [RingHom.map_mulVec, Matrix.map_map, Pi.smul_apply, smul_eq_mul, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 hα, zero_mul] at this
    exact this
  have h₄ : ∀ n : ℕ, Dof (fun i => MvPowerSeries.map (q.comp β) (B.G.F i)) (fun i => q (e i))
      (MvPowerSeries.map (q.comp β) (ev (n := 1) ![B.A.act a] r) ^ n) = 0 := fun n => by
    induction n with
    | zero => rw [pow_zero, ← map_one (C : _ →+* PS (O ⧸ I) 1 d), GE.dof_C]
    | succ n ih => rw [pow_succ, GE.dof_mul, ih, h₃, mul_zero, mul_zero, add_zero]
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, map_sub, map_mul, InvDerMap.map_Dof, MvPowerSeries.map_C]
  simp only [fO, mm, map_mul, map_pow, MvPowerSeries.map_C]
  rw [GE.dof_mul, h₄, GE.dof_C_mul, hS]
  have : ∀ a b c e : PS (O ⧸ I) 1 d, a * b * 0 + c * (a * (e * b)) - e * (a * b * c) = 0 := fun a b c e => by ring
  rw [this, map_zero]
end GlobalTheory.EigenGerm
