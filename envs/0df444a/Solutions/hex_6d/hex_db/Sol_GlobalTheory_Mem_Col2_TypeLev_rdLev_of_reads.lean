-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TypeLev.rdLev_of_reads
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:45:41.0818+00:00
-- url     : https://prove2.me/submissions/30d2ac8d-4d39-4826-ace1-1eef4f6dbdeb

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_90.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitStab
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfOfDecoRaw
import Theorems.hex_ed.hex_97.Thm_GlobalTheory_Mem_Col2_TypeLev_gl_ext
import Theorems.hex_8f.hex_dd.Thm_GlobalTheory_Mem_Col2_TypeLev_isPtOf_mul_inv
import Theorems.hex_c0.hex_61.Thm_GlobalTheory_Mem_Col2_TypeLev_glg_free
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_49.hex_0e.Thm_Formalism_L2_Col_mem_mirabolicLevel_iff_reduction
import Theorems.hex_be.hex_5b.Thm_Formalism_L2_Col_rll_redAt_congr
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_70.hex_c1.Thm_GlobalTheory_UnitarySplit_gl_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E] {hc : CMData F E} [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.Mem.Col2.TypeLev
theorem _root_.solution {X : Fields} {hc : CMData X.F X.E} {n : ℕ} [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))} [IsEmpty Q]
    (Λ : LevFam X.E X.K n SG) (Θ : LevQFam X.E X.K n Q) (emb : X.K →+* ℂ) {bad : Set (HeightOneSpectrum (𝓞 X.F))}
    {U : Subgroup (GL (Fin n) (AfE X.F X.E))} {chi : U →* ℂˣ} {y k : GL (Fin n) (AfE X.F X.E)} {p : DecoF X.E n ST SG Q}
    (hp : IsPtOf hc (y * k) p) (hk : ∀ v ∈ bad, bc (prV (E := X.E) v) k = 1) (hT : ∀ P ∈ ST, underPl X.F P ∉ bad)
    (hlev : ∀ x q, IsPtOf hc (y * x * k) q → (x ∈ U ↔ ∃ κ : FrmG Λ Θ, ufGL X.E n κ.1 = 1 ∧ FrmG.incl Λ Θ κ • p = q))
    (hchr : ∀ (x : U) (κ : FrmG Λ Θ), ufGL X.E n κ.1 = 1 → IsPtOf hc (y * x.1 * k) (FrmG.incl Λ Θ κ • p) →
      ((chi x : ℂˣ) : ℂ) = emb ((Λ.chr κ.2.1 * Θ.chr κ.2.2 : X.Kˣ) : X.K)) :
    RdLev hc U chi bad Λ emb := by
  intro z hz hzU h1
  have hJ : z ∈ J0 hc n ST := by
    refine (mem_mirabolicLevel_iff_reduction hc n ST).2 ⟨hzU, hz, fun P hP => ?_⟩
    rw [rll_redAt_congr n (v := underPl X.F P) rfl _ 1 (by rw [h1 _ (hT P hP)]; exact (map_one _).symm), map_one]
    exact one_mem _
  have hzk : z * k = k * z := gl_ext fun v => by
    rw [map_mul, map_mul]
    by_cases hv : v ∈ bad
    · rw [hk v hv, one_mul, mul_one]
    · rw [h1 v hv, one_mul, mul_one]
  have hq := isPtOf_mul_inv hp (⟨z, hJ⟩ : J0 hc n ST)⁻¹
  rw [show y * k * ((⟨z, hJ⟩ : J0 hc n ST)⁻¹).1⁻¹ = y * z * k by
    rw [Subgroup.coe_inv, inv_inv, mul_assoc, ← hzk, mul_assoc], map_inv] at hq
  have hm : (∀ w : SG, redAt 1 w.1 ⟨z, hz⟩ ∈ (Λ w).H) ↔ redG hc n ST SG ⟨z, hJ⟩ ∈ Λ.grp :=
    ⟨fun h w _ => h w, fun h w => h w (Set.mem_univ w)⟩
  refine ⟨(hlev z _ hq).trans (Iff.trans ⟨?_, fun h => ⟨(1, ⟨_, inv_mem h⟩, 1), map_one _, rfl⟩⟩ hm.symm), fun hU h => ?_⟩
  · rintro ⟨⟨γ, a, c⟩, hγ, e⟩
    obtain rfl : γ = 1 := Subtype.ext ((toGLm X.E n).injective (hγ.trans (map_one _).symm))
    have := glg_free e
    rw [← inv_mem_iff, ← this]
    exact a.2
  · rw [hchr ⟨z, hU⟩ (1, (⟨_, hm.1 h⟩ : Λ.grp)⁻¹, 1) (map_one _) hq]
    show emb ((Λ.chr (⟨_, hm.1 h⟩ : Λ.grp)⁻¹ * Θ.chr 1 : X.Kˣ) : X.K) = _
    rw [map_one, mul_one, map_inv, Units.val_inv_eq_inv_val, map_inv₀, LevFam.chr_apply, Units.coe_prod, map_prod,
      Finset.prod_inv_distrib]
    rfl
end GlobalTheory.Mem.Col2.TypeLev
