-- Prove2me | solution 1 for GlobalTheory.ThKLocSS.socleOver_stable_kInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:04:21.470194+00:00
-- url     : https://prove2.me/submissions/4ce77517-11be-4a41-9ca7-af407ecad561

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_75.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleGlobalProductFormula
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_52.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingArchimedean
import Theorems.hex_55.hex_a8.Thm_GlobalTheory_ThKLocSS_commute_of_evI_evFin
import Theorems.hex_8d.hex_c4.Thm_GlobalTheory_ThKLocSS_isSimpleOver_map
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_16.hex_14.Thm_GlobalTheory_FinWeilO_IsLatRep_comm
import Theorems.hex_26.hex_08.Thm_GlobalTheory_FinWeil_IsHeis_comm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_6a.hex_bb.Thm_GlobalTheory_PolCompact_polData_stable_kInf
import Theorems.hex_79.hex_ee.Thm_GlobalTheory_Published_SvN_Ops_comm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d0.hex_27.Thm_GlobalTheory_ThKLocSS_le_socleOver
import Theorems.hex_07.hex_b6.Thm_GlobalTheory_ThKLocSS_le_socleOver_of_simple
import Theorems.hex_de.hex_15.Thm_GlobalTheory_ThetaFacCompl_inv_mem_KInf
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThKLocSS
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThKLocSS
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple B G X om om' → ∀ N, GlobalTheory.ThetaFac.IsMaxTh B om (GlobalTheory.ThK.PolData B G.M) N → (∀ Ψ ∈ GlobalTheory.ThK.PolData B G.M, G.M.I om Ψ = 0 → Ψ ∈ N) → ∀ v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F, ∀ k ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.KInf σ G.W B.emb, ∀ Φ ∈ GlobalTheory.ThKLocSS.socleOver (GlobalTheory.ThKLocSS.opsAt om v) N (GlobalTheory.ThK.PolData B G.M), om (1, k) Φ ∈ GlobalTheory.ThKLocSS.socleOver (GlobalTheory.ThKLocSS.opsAt om v) N (GlobalTheory.ThK.PolData B G.M) := by
  intro hK F E _ _ _ _ _ σ B a a' G X om om' h N hN _ v k hk Φ hΦ
  have hk' := GlobalTheory.ThetaFacCompl.inv_mem_KInf B.emb hk
  set D := GlobalTheory.ThK.PolData B G.M
  set T := opsAt om v
  set f := om (1, k)
  set g := om (1, k⁻¹)
  have hfg : f * g = 1 := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, mul_inv_cancel, ← Prod.one_eq_mk, map_one]
  have hgf : g * f = 1 := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, inv_mul_cancel, ← Prod.one_eq_mk, map_one]
  have comm : ∀ k₀ ∈ KInf σ G.W B.emb, ∀ t ∈ T, t * om (1, k₀) = om (1, k₀) * t := by
    rintro k₀ hk₀ _ ⟨h₀, hh₀, rfl⟩
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one,
      commute_of_evI_evFin v hk₀.1 hh₀]
  have hfN : N.map f ≤ N := Submodule.map_le_iff_le_comap.2 fun x hx => hN.stab.cpt k hk x hx
  have hgN : N.map g ≤ N := Submodule.map_le_iff_le_comap.2 fun x hx => hN.stab.cpt k⁻¹ hk' x hx
  have hfD : ∀ x ∈ D, f x ∈ D := fun x hx =>
    GlobalTheory.PolCompact.polData_stable_kInf hK.base h.base h.geo.hV h.geo.hW h.geo.hM h.weil hk hx
  have hle : socleOver T N D ≤ (socleOver T N D).comap f := by
    refine sup_le (fun x hx => le_socleOver T N D (hfN ⟨x, hx, rfl⟩)) (sSup_le ?_)
    rintro S ⟨hSD, hS⟩
    refine Submodule.map_le_iff_le_comap.1 (le_socleOver_of_simple T ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩; exact hfD x (hSD hx)
    · exact isSimpleOver_map f g hfg hgf hfN hgN (comm k hk) (comm k⁻¹ hk') hS
  exact hle hΦ
end GlobalTheory.ThKLocSS
