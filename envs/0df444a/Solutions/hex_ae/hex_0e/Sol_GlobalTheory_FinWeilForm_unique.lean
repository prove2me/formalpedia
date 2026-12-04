-- Prove2me | solution 1 for GlobalTheory.FinWeilForm.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:16:47.324394+00:00
-- url     : https://prove2.me/submissions/58af2913-ffa8-4602-8b06-7722d56abb62

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_4e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitCharacter
import Definitions.hex_fe.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceHalfHeisenbergInvariantForm
import Definitions.hex_4b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaThetaFunctionsOrientedPair
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_78.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalHomLatticeOfKeepsCompletedLatticesStatement
import Definitions.hex_e5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocalStatement
import Definitions.hex_a1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryCharacterTrivialAtNonsplitPlaceStatement
import Definitions.hex_fb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteWeilRepEqLatticeIntertwinerMulCharacter
import Theorems.hex_2a.hex_82.Thm_GlobalTheory_FinWeilForm_exists_vacuum
import Theorems.hex_47.hex_d2.Thm_GlobalTheory_FinWeilForm_exists_character
import Theorems.hex_00.hex_a6.Thm_GlobalTheory_FinWeilForm_finMat_one
import Theorems.hex_97.hex_cb.Thm_GlobalTheory_FinWeilForm_exists_isDetAt
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_55.hex_67.Thm_GlobalTheory_FinWeilO_IsLatRep_inert
import Theorems.hex_f2.hex_60.Thm_GlobalTheory_FinWeilO_IsLatRep_split
import Theorems.hex_b8.hex_2e.Thm_GlobalTheory_FinWeilO_exists_isLatRep
import Theorems.hex_2e.hex_77.Thm_GlobalTheory_FinWeil_exists_goodNorm
import Theorems.hex_4b.hex_6d.Thm_GlobalTheory_HalfCoinv_exists_invariant_form
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_f0.hex_09.Thm_GlobalTheory_SplitDetCharacter_exists_character
import Theorems.hex_d5.hex_7e.Thm_GlobalTheory_SplitPlace_mt_one
import Theorems.hex_67.hex_76.Thm_GlobalTheory_SplitScalar_exists_invariant_form
import Theorems.hex_8a.hex_1b.Thm_GlobalTheory_T_adelic_unitary_character_trivial_at_nonsplit_place
import Theorems.hex_00.hex_46.Thm_GlobalTheory_T_mem_localHomLattice_of_keeps_completedLattices
import Theorems.hex_e1.hex_22.Thm_GlobalTheory_T_unitaryAdelicCharacter_trivial_of_local
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_3e.hex_49.Thm_GlobalTheory_ThetaMeanSquareForm_exists_invariant_form
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.RatAut
open scoped TensorProduct Kronecker ComplexOrder Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinWeilForm
open GlobalTheory.SplitDetChar GlobalTheory.SplitScalar
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {χS χT : (AE D)ˣ →* Circle}
namespace GlobalTheory.FinWeilForm
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
    {o₁ o₂ : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    (h₁ : IsFinWeil ψ S T ΛS ΛT χS χT o₁) (h₂ : IsFinWeil ψ S T ΛS ΛT χS χT o₂) (p : GA D S × GA D T)
    (f : WO S T → ℂ) (hf : IsThetaFunO ψ S T f) : o₁ p f = o₂ p f := by
  obtain ⟨ν, hc, hν⟩ := exists_character hψ h₁ h₂
  obtain ⟨lam, hlam, -⟩ := exists_goodNorm D
  obtain ⟨w, Om, hOm⟩ := exists_isLatRep hψ hS hT hlam
  obtain ⟨f₀, f0, hf₀, hvac⟩ := exists_vacuum hψ hOm
  have key : ∀ q, o₁ q f₀ = f₀ → o₂ q f₀ = f₀ → ν q = 1 := fun q a b => by
    have := hν q f₀ hf₀
    rw [a, b] at this
    exact Circle.ext (smul_left_injective ℂ f0 (this.symm.trans (one_smul ℂ f₀).symm))
  have hreal : ∀ g ∈ GinfC S, ∀ k ∈ GinfC T, ν (g, k) = 1 := fun g hg k hk =>
    key _ (h₁.triv g hg k hk _ hf₀) (h₂.triv g hg k hk _ hf₀)
  have hsplit : ∀ e, IsSplitIdem D e → ∀ g k, SuppAt e S g → SuppAt e T k → ν (g, k) = 1 := fun e he g k hg hk => by
    obtain ⟨x, hx⟩ := exists_isDetAt he S g
    obtain ⟨y, hy⟩ := exists_isDetAt he T k
    obtain ⟨r, hr, a⟩ := h₁.split e he g k hg hk x y hx hy
    obtain ⟨r', hr', b⟩ := h₂.split e he g k hg hk x y hx hy
    obtain ⟨ℓ, hℓ, f₁, hf₁, h0⟩ := GlobalTheory.HalfCoinv.exists_invariant_form D ψ hψ S T e he
    have c := a ℓ hℓ f₁ hf₁
    rw [hν _ _ hf₁, map_smul, b ℓ hℓ f₁ hf₁, smul_eq_mul, ← mul_assoc, ← mul_assoc] at c
    have c2 := mul_right_cancel₀ (Circle.coe_ne_zero _) (mul_right_cancel₀ h0 c)
    have c3 := congrArg norm c2
    rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg hr'.le] at c3
    rw [c3] at c2
    exact Circle.ext (mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (c2.trans (one_mul _).symm))
  have hin : ∀ v η, NonSplitAt D v η → ∀ g k, SuppPl η S g → SuppPl η T k →
      (∀ u, u ∈ (latO S T ΛS ΛT fun w => w = v) ↔ actO S T g k u ∈ (latO S T ΛS ΛT fun w => w = v)) →
      ν (g, k) = 1 := fun v η hv g k hg hk hst =>
    key _ (h₁.inert v η hv g k hg hk hst _ hf₀ (hvac v η hv)) (h₂.inert v η hv g k hg hk hst _ hf₀ (hvac v η hv))
  have s1 : ∀ (V : HSp D) (a : AE D) i j,
      a * (Formalism.L2.Theta.mt V 1 - 1) i j = (Formalism.L2.Theta.mt V 1 - 1) i j := fun V a i j => by
    rw [mt_one, sub_self, Matrix.zero_apply, mul_zero]
  have hl := GlobalTheory.T.unitaryAdelicCharacter_trivial_of_local D S (ν.comp (MonoidHom.inl _ _)) (hc.comp (Continuous.prodMk_left 1))
    (fun g hg => hreal g hg 1 (one_mem _)) (fun e he g hg => hsplit e he g 1 hg (s1 T _))
    fun v η hv => GlobalTheory.T.adelic_unitary_character_trivial_at_nonsplit_place D S ΛS hS v η hv _ fun g hg hst => hin v η hv g 1 hg (s1 T _)
      (GlobalTheory.T.mem_localHomLattice_of_keeps_completedLattices D S T ΛS ΛT hS hT v η hv.1 g 1 hst fun y => by rw [finMat_one, Matrix.one_mulVec])
  have hr := GlobalTheory.T.unitaryAdelicCharacter_trivial_of_local D T (ν.comp (MonoidHom.inr _ _)) (hc.comp (Continuous.prodMk_right 1))
    (fun g hg => hreal 1 (one_mem _) g hg) (fun e he g hg => hsplit e he 1 g (s1 S _) hg)
    fun v η hv => GlobalTheory.T.adelic_unitary_character_trivial_at_nonsplit_place D T ΛT hT v η hv _ fun g hg hst => hin v η hv 1 g (s1 S _) hg
      (GlobalTheory.T.mem_localHomLattice_of_keeps_completedLattices D S T ΛS ΛT hS hT v η hv.1 1 g (fun y => by rw [finMat_one, Matrix.one_mulVec]) hst)
  have h1 : ν p = 1 := by
    have : p = (p.1, 1) * (1, p.2) := Prod.ext (mul_one _).symm (one_mul _).symm
    rw [this, map_mul, show ν (p.1, 1) = 1 from hl p.1, show ν (1, p.2) = 1 from hr p.2, mul_one]
  rw [hν p f hf, h1, Circle.coe_one, one_smul]
end GlobalTheory.FinWeilForm
