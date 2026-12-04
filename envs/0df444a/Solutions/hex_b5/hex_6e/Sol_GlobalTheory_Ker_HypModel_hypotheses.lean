-- Prove2me | solution 1 for GlobalTheory.Ker.HypModel.hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:43:04.396797+00:00
-- url     : https://prove2.me/submissions/553676f9-d2fe-40d6-80a4-2ddb0fd335bf

import Mathlib
import Definitions.hex_bf.hex_b5.Def_Development_AbelianVarietyTheory_Statements_HaarFundamentalDomain_KernelSt
import Definitions.hex_09.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCtxBase
import Definitions.hex_94.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionFundamentalDomainInnerProductBasic
import Definitions.hex_5d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsWeakOneOfRankZero
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_dc.hex_91.Def_Development_AbelianVarietyTheory_Statements_HaarFundamentalDomain_ExistsHaarFundDom
import Theorems.hex_37.hex_c9.Thm_GlobalTheory_Ker_HypModel_exists_haar_fundDom
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_15.hex_25.Thm_GlobalTheory_Ker_Base_level_base_fam
import Theorems.hex_cf.hex_6a.Thm_GlobalTheory_Ker_Inhab_exists_ctx_base
import Theorems.hex_60.hex_74.Thm_GlobalTheory_Ker_ScalarProduct_ip_basic
import Theorems.hex_cf.hex_0c.Thm_GlobalTheory_Ker_isWeak_one_of_rank_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.HypModel
namespace GlobalTheory.Ker.HypModel
theorem _root_.solution (D : D7) (p q : ℕ) : ∃ (S T : HSp D) (C : Ctx S T), T.rank = p + q ∧ C.X.p0 = p ∧
    4 * (Module.finrank ℚ D.host.E * T.rank) + 4 ≤ S.rank ∧ T.rank ≤ S.rank ∧
    (∃ μ 𝓕, IsCovolOne (ratL T S) μ 𝓕) ∧
    (∃ (Lv : SW.Level C.X) (M : ℕ) (B : C.Bas) (f' : WO S T → ℂ), IdemTwo Lv.w ∧ 0 < M ∧
      (M : 𝓞 D.host.E) ∈ Lv.𝔪 ∧ C.IsB B ∧ C.IsBase Lv B f') ∧
    C.IsFam (fun _ : Fin 1 => 1) ∧
    (∃ (ν : Measure (GA D S)) (𝓖 : Set (GA D S)), ν.IsHaarMeasure ∧ IsFundamentalDomain (GQ S) 𝓖 ν) ∧
    (∃ ν : Measure (GA D T), ν.IsHaarMeasure) ∧
    (p + q = 0 → ∃ om, IsWeak C.ψ S T om) := by
  obtain ⟨S, T, C, h1, h2, h3, -, -, Lv, B, f, hw, hB, hf⟩ :=
    GlobalTheory.Ker.Inhab.exists_ctx_base D (2 * (Module.finrank ℚ D.host.E * (p + q)) + 2 + (p + q)) p q
  have hr : T.rank = p + q := by rw [← C.hr, h2, h3]
  obtain ⟨ν, 𝓖, hν, -⟩ := exists_haar_fundDom D T
  refine ⟨S, T, C, hr, h2, by rw [h1, hr]; omega, by rw [h1, hr]; omega,
    (GlobalTheory.Ker.ScalarProduct.ip_basic D S T C).1,
    ⟨Lv, Ideal.absNorm Lv.𝔪, B, f, hw, ?_, Ideal.absNorm_mem _, hB, hf⟩,
    (GlobalTheory.Ker.Base.level_base_fam D S T C).2.2, exists_haar_fundDom D S, ⟨ν, hν⟩,
    fun h0 => ⟨1, isWeak_one_of_rank_zero D _ S T (hr.trans h0)⟩⟩
  exact Nat.pos_of_ne_zero fun h => Lv.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
end GlobalTheory.Ker.HypModel
