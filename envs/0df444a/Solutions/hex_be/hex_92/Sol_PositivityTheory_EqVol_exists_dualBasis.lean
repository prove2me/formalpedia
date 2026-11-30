-- Prove2me | solution 1 for PositivityTheory.EqVol.exists_dualBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:23:18.778901+00:00
-- url     : https://prove2.me/submissions/c9de6558-32fd-48d0-bc72-a9a10c805e55

import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_ExistsDualBasis
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_3d.hex_33.Thm_PositivityTheory_EqVol_exists_smul_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
namespace PositivityTheory.EqVol
theorem _root_.solution {Λ : Submodule (𝓞 E) (Fin N → E)} (h : IsLat Λ) :
    ∃ (k : ℕ) (y : Fin k → Fin N → E) (l : Fin k → (Fin N → E) →ₗ[F] F), (∀ j, y j ∈ Λ) ∧
      (∀ j, ∀ x ∈ Λ, ∃ o : 𝓞 F, l j x = o) ∧ ∀ x, x = ∑ j, l j x • y j := by
  classical
  obtain ⟨hfg, hspan⟩ := h
  haveI : Module.Finite (𝓞 E) Λ := Module.Finite.iff_fg.2 hfg
  haveI : Module.Finite (𝓞 F) Λ := Module.Finite.trans (𝓞 E) Λ
  haveI : Module.FinitePresentation (𝓞 F) Λ := Module.finitePresentation_of_finite _ _
  haveI : Module.Flat (𝓞 F) Λ := IsDedekindDomain.flat_iff_torsion_eq_bot.2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
  haveI : Module.Projective (𝓞 F) Λ := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, f, g, -, -, hfg'⟩ := Module.Finite.exists_comp_eq_id_of_projective (𝓞 F) Λ
  have hne : ∀ s : nonZeroDivisors (𝓞 F), algebraMap (𝓞 F) F s ≠ 0 := fun s =>
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
  have hunit : ∀ {M : Type} [AddCommGroup M] [Module F M] [Module (𝓞 F) M] [IsScalarTower (𝓞 F) F M]
      (s : nonZeroDivisors (𝓞 F)), IsUnit (algebraMap (𝓞 F) (Module.End (𝓞 F) M) s) := by
    intro M _ _ _ _ s
    rw [Module.End.isUnit_iff]
    constructor
    · intro a b hab
      have hab' : (algebraMap (𝓞 F) F s) • a = (algebraMap (𝓞 F) F s) • b := by
        simpa [IsScalarTower.algebraMap_smul] using hab
      exact smul_right_injective M (hne s) hab'
    · intro b
      refine ⟨(algebraMap (𝓞 F) F s)⁻¹ • b, ?_⟩
      simp only [Module.algebraMap_end_apply]
      rw [← IsScalarTower.algebraMap_smul F (s : 𝓞 F), smul_smul, mul_inv_cancel₀ (hne s), one_smul]
  let ι : Λ →ₗ[𝓞 F] (Fin N → E) := Λ.subtype.restrictScalars (𝓞 F)
  haveI hloc : IsLocalizedModule (nonZeroDivisors (𝓞 F)) ι := by
    refine IsLocalizedModule.mk (fun s => hunit s) (fun v => ?_)
      (fun {x₁ x₂} hx => ⟨1, by simpa using Subtype.ext hx⟩)
    obtain ⟨m, hm0, hm⟩ := exists_smul_mem ⟨hfg, hspan⟩ v
    refine ⟨(⟨_, hm⟩, ⟨(m : 𝓞 F), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hm0)⟩), ?_⟩
    change (m : 𝓞 F) • v = _
    simp [ι, Nat.cast_smul_eq_nsmul]
  let gj : Fin n → (Λ →ₗ[𝓞 F] F) := fun j =>
    (Algebra.linearMap (𝓞 F) F) ∘ₗ (LinearMap.proj j) ∘ₗ g
  let L : Fin n → ((Fin N → E) →ₗ[F] F) := fun j =>
    (IsLocalizedModule.lift (nonZeroDivisors (𝓞 F)) ι (gj j) (fun s => hunit s)).extendScalarsOfIsLocalization
      (nonZeroDivisors (𝓞 F)) F
  have hL : ∀ j (x : Λ), L j (x : Fin N → E) = algebraMap (𝓞 F) F (g x j) := by
    intro j x
    exact LinearMap.congr_fun (IsLocalizedModule.lift_comp (nonZeroDivisors (𝓞 F)) ι (gj j) (fun s => hunit s)) x
  let yy : Fin n → Fin N → E := fun j => (f (Pi.single j 1) : Fin N → E)
  have hΛsum : ∀ x : Λ, (x : Fin N → E) = ∑ j, L j x • yy j := by
    intro x
    have hx : x = f (g x) := (LinearMap.congr_fun hfg' x).symm
    have hgx : g x = ∑ j, g x j • (Pi.single j 1 : Fin n → 𝓞 F) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, hgx]
    rw [map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hL, IsScalarTower.algebraMap_smul, map_smul]
    rfl
  have hall : ∀ v, v = ∑ j, L j v • yy j := by
    intro v
    obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors (𝓞 F)) ι v
    change (s : 𝓞 F) • v = (x : Fin N → E) at hs
    have h1 : (s : 𝓞 F) • (∑ j, L j v • yy j) = (s : 𝓞 F) • v := by
      rw [Finset.smul_sum]
      have hj : ∀ j, (s : 𝓞 F) • (L j v • yy j) = L j ((s : 𝓞 F) • v) • yy j := by
        intro j
        rw [LinearMap.map_smul_of_tower, smul_assoc]
      simp_rw [hj]
      rw [hs]
      exact (hΛsum x).symm
    rw [← IsScalarTower.algebraMap_smul F (s : 𝓞 F), ← IsScalarTower.algebraMap_smul F (s : 𝓞 F)] at h1
    exact (smul_right_injective _ (hne s) h1).symm
  exact ⟨n, yy, L, fun j => (f (Pi.single j 1)).2, fun j x hx => ⟨g ⟨x, hx⟩ j, hL j ⟨x, hx⟩⟩, hall⟩
end PositivityTheory.EqVol
