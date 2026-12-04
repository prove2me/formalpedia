-- Prove2me | solution 1 for GlobalTheory.SW.RecSum.phi_sum_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:16:34.098201+00:00
-- url     : https://prove2.me/submissions/bb23fea8-6813-4737-94ea-27f87062c1c2

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_09.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructurePropertiesStatement
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Theorems.hex_75.hex_bc.Thm_GlobalTheory_SW_RecSum_map_smul_mem
import Theorems.hex_56.hex_29.Thm_GlobalTheory_SW_RecSum_near_of_mem
import Theorems.hex_4d.hex_8e.Thm_GlobalTheory_SW_RecSum_Near_inf
import Theorems.hex_c3.hex_e8.Thm_GlobalTheory_SW_RecSum_cong_refl
import Theorems.hex_c3.hex_82.Thm_GlobalTheory_SW_RecSum_cong_map
import Theorems.hex_30.hex_cb.Thm_GlobalTheory_SW_RecSum_tens_mono
import Theorems.hex_80.hex_e2.Thm_GlobalTheory_SW_RecSum_row_mul
import Theorems.hex_c8.hex_3a.Thm_GlobalTheory_SW_RecSum_mul_mem_tens
import Theorems.hex_34.hex_48.Thm_GlobalTheory_SW_RecSum_mul_inv_transpose
import Theorems.hex_58.hex_38.Thm_GlobalTheory_SW_RecSum_inv_mulVec
import Theorems.hex_e7.hex_18.Thm_GlobalTheory_SW_RecSum_isSB_sum
import Theorems.hex_75.hex_a5.Thm_GlobalTheory_SW_RecSum_wG_sum
import Theorems.hex_4c.hex_c9.Thm_GlobalTheory_SW_RecSum_phi_eq_sum
import Theorems.hex_f3.hex_3f.Thm_GlobalTheory_SW_RecSum_exists_reps
import Theorems.hex_d5.hex_a6.Thm_GlobalTheory_SW_RecSum_finite_J
import Theorems.hex_c5.hex_b3.Thm_GlobalTheory_SW_RecSum_isVac_unitv
import Theorems.hex_87.hex_9a.Thm_GlobalTheory_SW_RecSum_wG_unitv
import Theorems.hex_a4.hex_41.Thm_GlobalTheory_SW_Lev_cong_refl
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_SW_TensVac_heisG_smul
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_68.hex_da.Thm_GlobalTheory_SW_heisG_laws
import Theorems.hex_1c.hex_f0.Thm_GlobalTheory_SW_wG_laws
import Theorems.hex_a3.hex_34.Thm_GlobalTheory_T_level_structure_properties
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.RecSum
open TensLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
namespace GlobalTheory.SW.RecSum
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ (D : Level X) (hn : r ≤ n) (M : ℕ), 0 < M → (M : 𝓞 E) ∈ D.𝔪 → ∀ v₀ : Lt E r → TF n g, (∀ L ∈ D.lats, IsVac X bas D.w (tens (stdL E n) (D.sh L)) (v₀ L)) → ∀ L ∈ D.lats, ∀ Λ ∈ Vset E n M, IsSB (D.phi bas hn v₀ L Λ) ∧ IsVac X bas D.w (tens Λ (D.sh L)) (unitv (projA X bas D.w (tens Λ (D.sh L)) (v₀ L))) ∧ (∀ L' ∈ D.lats, ∃ s : Finset (Matrix (Fin n) (Fin r) E), s.card = Nat.card D.J ∧ (∀ y ∈ s, y ∈ tens Λ ((Ideal.span {2} * conjI D.𝔪) • (L ⊓ L')) ∧ ‖D.dat hn y‖ = 1 ∧ ∀ y' ∈ s, (∀ k, Cong X D.𝔪 (y k) (y' k)) → y = y') ∧ D.phi bas hn v₀ L Λ = ∑ y ∈ s, D.dat hn y • heisG X bas y (unitv (projA X bas D.w (tens Λ (D.sh L)) (v₀ L))) ∧ D.phi bas hn v₀ L' Λ = ∑ y ∈ s, D.dat hn y • heisG X bas y (unitv (projA X bas D.w (tens Λ (D.sh L')) (v₀ L')))) ∧ ∀ γ ∈ D.grp, ∀ k : D.J, D.Red (fun i => (γ : Matrix (Fin r) (Fin r) E) *ᵥ D.β i) k → ∀ t : ℂ, ‖t‖ = 1 → wG X bas idx γ (v₀ L) = t • v₀ (mapL γ L) → wG X bas idx γ (D.phi bas hn v₀ L Λ) = (t * ((D.lam k : ℂˣ) : ℂ)⁻¹) • D.phi bas hn v₀ (mapL γ L) Λ := by
  intro E _ _ _ r X g bas idx n hs he D hn M _ hM v₀ h0 L hL Λ hΛ
  obtain ⟨hX, -, hg, hl, -, -, hd⟩ := GlobalTheory.T.level_structure_properties E r X g bas idx n hs he D hn
  haveI := finite_J D
  haveI : Fintype D.J := Fintype.ofFinite _
  have hv := fun L hL => isVac_unitv idx hs he hΛ (hl L hL).1 (h0 L hL)
  have hsb : ∀ (c : ℂ) (y : Matrix (Fin n) (Fin r) E) (v : TF n g), IsSB v →
      IsSB (c • heisG X bas y v) := fun c y v h =>
    TensVac.sb_smul c ((heisG_laws E r X g bas idx n hs he).2.2.2 y v h).1
  obtain ⟨f, h1, h2, h3, -⟩ := exists_reps idx hs he hn hM hΛ (near_of_mem hL)
  have hf := phi_eq_sum idx hs he hn hM hΛ hL v₀ (hv L hL) f h1 h2 h3
  refine ⟨hf ▸ isSB_sum _ _ fun i => hsb _ _ _ (hv L hL).1, hv L hL, fun L' hL' => ?_,
    fun γ hγ κ hκ t ht e => ?_⟩
  · obtain ⟨f, h1, h2, h3, h4⟩ :=
      exists_reps idx hs he hn hM hΛ ((near_of_mem hL).inf (near_of_mem hL'))
    have hinj : Function.Injective f := fun i j e => h2 i j fun k => e ▸ cong_refl _
    refine ⟨Finset.univ.image f, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card]
    · intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      refine ⟨h1 i, h4 i, fun y' hy' h => ?_⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy'
      rw [h2 i j h]
    · rw [Finset.sum_image hinj.injOn]
      exact phi_eq_sum idx hs he hn hM hΛ hL v₀ (hv L hL) f
        (fun i => tens_mono Λ (smul_mono_right _ inf_le_left) (h1 i)) h2 h3
    · rw [Finset.sum_image hinj.injOn]
      exact phi_eq_sum idx hs he hn hM hΛ hL' v₀ (hv L' hL') f
        (fun i => tens_mono Λ (smul_mono_right _ inf_le_right) (h1 i)) h2 h3
  · have hu := ((hg γ).1 hγ).1
    obtain ⟨hL', hsh⟩ := (hl L hL).2.2.2 γ hγ
    have n1 := near_of_mem ((hl _ hX).2.2.2 γ hγ).1
    have n2 := near_of_mem ((hl _ hX).2.2.2 γ⁻¹ (inv_mem hγ)).1
    have hw := wG_unitv idx hs he hΛ (hl L hL).1 hu (hsh ▸ (hl _ hL').1) (h0 L hL)
      (hsh ▸ h0 _ hL') ht e
    rw [← hsh] at hw
    have hf' := phi_eq_sum idx hs he hn hM hΛ hL' v₀ (hv _ hL')
      (fun i => f i * (γ : Matrix (Fin r) (Fin r) E)ᵀ)
      (fun i => mul_mem_tens (fun u hu => map_smul_mem (B := mapL γ L)
        ((Matrix.toLin' (γ : Matrix (Fin r) (Fin r) E)).restrictScalars (𝓞 E))
        (fun v hv => Submodule.mem_map_of_mem hv) _ hu) (h1 i))
      (fun i j h => h2 i j fun k => by
        have := cong_map n2 (h k)
        rwa [row_mul, row_mul, inv_mulVec, inv_mulVec] at this)
      (fun y hy => by
        rw [← mul_inv_transpose γ y, hd γ hγ κ hκ] at hy
        obtain ⟨i, hi⟩ := h3 _ (right_ne_zero_of_mul hy)
        refine ⟨i, fun k => ?_⟩
        rw [← mul_inv_transpose γ y, row_mul, row_mul (f i)]
        exact cong_map n1 (hi k))
    have H := wG_laws E r X g bas idx n hs he γ hu
    rw [hf, hf', wG_sum hs he hu _ _ fun i => hsb _ _ _ (hv L hL).1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(H _ ((heisG_laws E r X g bas idx n hs he).2.2.2 _ _ (hv L hL).1).1).2.2.2.1,
      (H _ (hv L hL).1).2.2.2.2.2.2, hw, TensVac.heisG_smul, hd γ hγ κ hκ, smul_smul, smul_smul]
    congr 1
    have := (D.lam κ).ne_zero
    field_simp
end GlobalTheory.SW.RecSum
