-- Prove2me | solution 1 for GlobalTheory.CentralExt.glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:30:51.930448+00:00
-- url     : https://prove2.me/submissions/e04b3cc6-a255-4972-8b33-559b406327bf

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_4b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CentralExtensionCommutatorSqStatement
import Definitions.hex_0c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSymplecticBasisToMatrixOffDiagDvd
import Definitions.hex_ee.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomToKernelSqCentralExtensionSlTwoZMod
import Theorems.hex_97.hex_f2.Thm_GlobalTheory_CentralExt_exists_ker_mul_commutator
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open scoped MatrixGroups TensorProduct commutatorElement
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.CentralExt
namespace GlobalTheory.CentralExt
theorem _root_.solution : ∀ (k : ℕ) (G G₁ G₂ : Type) [Group G] [Group G₁] [Group G₂] (ρ₁ : G →* G₁) (ρ₂ : G →* G₂), (∀ g₁ g₂, ∃ g, ρ₁ g = g₁ ∧ ρ₂ g = g₂) → (∀ g, ρ₁ g = 1 → ρ₂ g = 1 → g = 1) → commutator G₁ = ⊤ → (∀ (E : Type) [Group E] (π : E →* G₁), Function.Surjective π → π.ker ≤ Subgroup.center E → (∀ x ∈ π.ker, x ^ k = 1) → ∀ x ∈ π.ker, x ∈ commutator E → x ^ 2 = 1) → (∀ (E : Type) [Group E] (π : E →* G₂), Function.Surjective π → π.ker ≤ Subgroup.center E → (∀ x ∈ π.ker, x ^ k = 1) → ∀ x ∈ π.ker, x ∈ commutator E → x ^ 2 = 1) → (∀ (E : Type) [Group E] (π : E →* G), Function.Surjective π → π.ker ≤ Subgroup.center E → (∀ x ∈ π.ker, x ^ k = 1) → ∀ x ∈ π.ker, x ∈ commutator E → x ^ 2 = 1) := by
  intro k G G₁ G₂ _ _ _ ρ₁ ρ₂ hsur hinj hperf Q₁ Q₂ E _ π hs hc hk x hx hxc
  let E₁ : Subgroup E := (ρ₂.comp π).ker
  let E₂ : Subgroup E := (ρ₁.comp π).ker
  let π₁ : E₁ →* G₁ := (ρ₁.comp π).comp E₁.subtype
  let π₂ : E₂ →* G₂ := (ρ₂.comp π).comp E₂.subtype
  have s₁ : Function.Surjective π₁ := by
    intro g
    obtain ⟨g', h1, h2⟩ := hsur g 1
    obtain ⟨e, rfl⟩ := hs g'
    exact ⟨⟨e, h2⟩, h1⟩
  have s₂ : Function.Surjective π₂ := by
    intro g
    obtain ⟨g', h1, h2⟩ := hsur 1 g
    obtain ⟨e, rfl⟩ := hs g'
    exact ⟨⟨e, h1⟩, h2⟩
  have k₁ : ∀ y ∈ π₁.ker, (y : E) ∈ π.ker := fun y hy => hinj _ hy y.2
  have k₂ : ∀ y ∈ π₂.ker, (y : E) ∈ π.ker := fun y hy => hinj _ y.2 hy
  have q₁ := Q₁ E₁ π₁ s₁ (fun y hy => Subgroup.mem_center_iff.2 fun z =>
      Subtype.ext (Subgroup.mem_center_iff.1 (hc (k₁ y hy)) z))
    (fun y hy => Subtype.ext (hk y (k₁ y hy)))
  have q₂ := Q₂ E₂ π₂ s₂ (fun y hy => Subgroup.mem_center_iff.2 fun z =>
      Subtype.ext (Subgroup.mem_center_iff.1 (hc (k₂ y hy)) z))
    (fun y hy => Subtype.ext (hk y (k₂ y hy)))
  have cen : ∀ (y : E₁) (z : E₂), ⁅(y : E), (z : E)⁆ ∈ Subgroup.center E := by
    intro y z
    apply hc
    have hy : ρ₂ (π y) = 1 := y.2
    have hz : ρ₁ (π z) = 1 := z.2
    apply hinj
    · simp [map_commutatorElement, hz]
    · simp [map_commutatorElement, hy]
  have comm : ∀ (y : E₁) (z : E₂), (y : E) * z = z * y := by
    intro y z
    let φ : E₁ →* Subgroup.center E := MonoidHom.mk' (fun y => ⟨_, cen y z⟩) (by
      intro y y'
      apply Subtype.ext
      have h := Subgroup.mem_center_iff.1 (cen y' z) y
      have h' := Subgroup.mem_center_iff.1 (cen y' z) ⁅(y : E), (z : E)⁆
      change ⁅(y : E) * y', (z : E)⁆ = ⁅(y : E), (z : E)⁆ * ⁅(y' : E), (z : E)⁆
      rw [h']
      calc ⁅(y : E) * y', (z : E)⁆ = (y * ⁅(y' : E), (z : E)⁆) * (z * (y : E)⁻¹ * (z : E)⁻¹) := by
            simp only [commutatorElement_def]; group
        _ = _ := by rw [h]; simp only [commutatorElement_def]; group)
    obtain ⟨a, ha, c, hc', rfl⟩ := exists_ker_mul_commutator π₁ s₁ hperf y
    have h1 : φ c = 1 := by
      have h0 : (commutator E₁).map φ = ⊥ := by
        rw [commutator_def, Subgroup.map_commutator,
          Subgroup.commutator_eq_bot_iff_le_centralizer]
        intro e _
        exact Subgroup.mem_centralizer_iff.2 fun g _ =>
          Subtype.ext (Subgroup.mem_center_iff.1 e.2 g)
      exact (Subgroup.map_eq_bot_iff _).1 h0 hc'
    have h2 : (c : E) * z = z * c := commutatorElement_eq_one_iff_mul_comm.1 (congrArg Subtype.val h1)
    have h3 : (z : E) * a = a * z := Subgroup.mem_center_iff.1 (hc (k₁ a ha)) z
    change (a : E) * c * z = z * (a * c)
    rw [mul_assoc, h2, ← mul_assoc, ← h3, mul_assoc]
  let μ : E₁ × E₂ →* E := MonoidHom.noncommCoprod E₁.subtype E₂.subtype comm
  have sμ : Function.Surjective μ := by
    intro e
    obtain ⟨y, hy⟩ := s₁ (ρ₁ (π e))
    have hy' : ρ₁ (π y) = ρ₁ (π e) := hy
    refine ⟨(y, ⟨(y : E)⁻¹ * e, ?_⟩), ?_⟩
    · change ρ₁ (π _) = 1
      simp [hy']
    · change (y : E) * ((y : E)⁻¹ * e) = e
      group
  have h1 : (commutator (E₁ × E₂)).map μ = commutator E := by
    rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective μ sμ,
      ← commutator_def]
  rw [← h1] at hxc
  obtain ⟨⟨y, z⟩, hyz, rfl⟩ := hxc
  have hy : y ∈ commutator E₁ := by
    have : (commutator (E₁ × E₂)).map (MonoidHom.fst E₁ E₂) ≤ commutator E₁ := by
      rw [commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact this ⟨_, hyz, rfl⟩
  have hz : z ∈ commutator E₂ := by
    have : (commutator (E₁ × E₂)).map (MonoidHom.snd E₁ E₂) ≤ commutator E₂ := by
      rw [commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact this ⟨_, hyz, rfl⟩
  have hx' : π y * π z = 1 := by rw [← map_mul]; exact hx
  have hy0 : ρ₂ (π y) = 1 := y.2
  have hz0 : ρ₁ (π z) = 1 := z.2
  have hy1 : y ∈ π₁.ker := by
    have := congrArg ρ₁ hx'
    rw [map_mul, hz0, mul_one, map_one] at this
    exact this
  have hz1 : z ∈ π₂.ker := by
    have := congrArg ρ₂ hx'
    rw [map_mul, hy0, one_mul, map_one] at this
    exact this
  rw [← map_pow, Prod.pow_mk, q₁ y hy1 hy, q₂ z hz1 hz]
  exact map_one μ
end GlobalTheory.CentralExt
