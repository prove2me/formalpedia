-- Prove2me | solution 1 for GlobalTheory.SectionProduct.ratio_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:07:03.577938+00:00
-- url     : https://prove2.me/submissions/e662d096-9e4d-4512-807a-9bc5cebd1a6f

import Mathlib
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_14.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BirationalOfFormRatiosFullTrdegStatement
import Definitions.hex_dc.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitRecord
import Definitions.hex_89.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CuspEqZeroOfGenericValues
import Definitions.hex_69.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveLocOfCountQAt
import Definitions.hex_a6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimesStatement
import Definitions.hex_cf.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveModelExistsAllPrimesAllPointsStatement
import Definitions.hex_10.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FractionToIntegralSectionSmulEq
import Theorems.hex_e0.hex_c2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coe_toHK0
import Theorems.hex_70.hex_8a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_reduction_eq_zero_iff_mem_ideal_smul
import Theorems.hex_93.hex_5a.Thm_GlobalTheory_SectionProduct_lwZ_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
section
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
private theorem portHelper8d0063a3befc (u : WeightFamilies.Wt D j) (F : B.Cusp j u) : emb X la N (X.inc u F) ∈ Vw X la N u := Submodule.subset_span ⟨F, rfl⟩
end
end Formalism.MainNotions.Gaps.EtaleWeightGaps
end
end


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BigRec
open GlobalTheory GlobalTheory.SectionProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) {ka wL wF : WeightFamilies.Wt D j}
  (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

theorem solution (Ω : Type) [CommRing Ω] [Algebra B.KO Ω] (gF : X.Forms →ₐ[B.KO] Ω) (g0 F : B.Cusp j wF)
    (b : ↥(Frac0 X la G.w)) (hb : b • resF G la g0 = resF G la F) :
    Ideal.Quotient.mk (Ideal.map (phiZ X la G.N Ω gF G.w) (Jid X la G.w)) (phiZ X la G.N Ω gF G.w b) *
      Ideal.Quotient.mk (Ideal.map (phiZ X la G.N Ω gF G.w) (Jid X la G.w))
        (lwZ X la G.N Ω gF G.w (algebraMap (Rp X la G.N) (Lw X la G.w) (emb X la G.N (X.inc wF g0)))) =
      Ideal.Quotient.mk (Ideal.map (phiZ X la G.N Ω gF G.w) (Jid X la G.w))
        (lwZ X la G.N Ω gF G.w (algebraMap (Rp X la G.N) (Lw X la G.w) (emb X la G.N (X.inc wF F)))) := by
  set x0 := toHK0 X la G.w wF ⟨emb X la G.N (X.inc wF g0), Formalism.MainNotions.Gaps.EtaleWeightGaps.portHelper8d0063a3befc X la G.N wF g0⟩ with hx0
  set x1 := toHK0 X la G.w wF ⟨emb X la G.N (X.inc wF F), Formalism.MainNotions.Gaps.EtaleWeightGaps.portHelper8d0063a3befc X la G.N wF F⟩ with hx1
  have h0 : toA0K X la G.w wF (b • x0 - x1) = 0 := by
    rw [map_sub, map_smul, sub_eq_zero]
    exact hb
  have h1 := lwZ_mem X G la Ω gF _ ((reduction_eq_zero_iff_mem_ideal_smul X la G.w wF _).1 h0)
  have e : ((b • x0 - x1 : ↥(HK X la G.w wF)) : Lw X la G.w) =
      (b : Lw X la G.w) * algebraMap (Rp X la G.N) (Lw X la G.w) (emb X la G.N (X.inc wF g0)) -
        algebraMap (Rp X la G.N) (Lw X la G.w) (emb X la G.N (X.inc wF F)) := by
    rw [Submodule.coe_sub, Submodule.coe_smul, hx0, hx1, coe_toHK0, coe_toHK0]
    rfl
  rw [e, map_sub, map_mul] at h1
  rw [← map_mul]
  exact Ideal.Quotient.eq.2 h1
