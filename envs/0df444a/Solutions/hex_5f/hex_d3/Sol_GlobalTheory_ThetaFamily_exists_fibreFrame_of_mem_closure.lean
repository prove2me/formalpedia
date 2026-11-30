-- Prove2me | solution 1 for GlobalTheory.ThetaFamily.exists_fibreFrame_of_mem_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:54:20.179134+00:00
-- url     : https://prove2.me/submissions/ef06c9ac-de45-4a04-9127-65d7c31939b5

import Mathlib
import Definitions.hex_1c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOfFiniteOfClosedFibres
import Definitions.hex_cc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsValuesLineFibre
import Definitions.hex_9d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFibreFrameOfMemClosure
import Theorems.hex_d9.hex_24.Thm_GlobalTheory_ThetaFamily_exists_chart_point
import Theorems.hex_74.hex_97.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_rescale
import Theorems.hex_f9.hex_50.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_ratio
import Theorems.hex_6c.hex_94.Thm_GlobalTheory_ThetaFamily_mem_chart_iff
import Theorems.hex_d9.hex_34.Thm_GlobalTheory_ThetaFamily_exists_entire_quotient
import Theorems.hex_e9.hex_d5.Thm_GlobalTheory_ThetaFamily_exists_quotient_closure
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open scoped Topology
open Filter
open GlobalTheory GlobalTheory.ThetaFamily
variable {g m : ℕ} {S : Scheme.{0}} {G : Over S} [GrpObj G] {L : RigLB G}
variable {B : Set (Fin m → ℂ)} {y : (Fin m → ℂ) → (Sp ℂ ⟶ S)} {e : (Fin m → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ G.left)}
  {θ : (Fin m → ℂ) → (Fin g → ℂ) → ℂ}
namespace GlobalTheory.ThetaFamily
theorem _root_.solution (he : ∀ b ∈ B, ∀ z, e b z ≫ G.hom = y b)
    (hol : IsHolTo (B ×ˢ Set.univ) (fun bz : (Fin m → ℂ) × (Fin g → ℂ) => e bz.1 bz.2))
    (hd : DifferentiableOn ℂ (fun bz : (Fin m → ℂ) × (Fin g → ℂ) => θ bz.1 bz.2) (B ×ˢ Set.univ))
    (hnz : ∀ b ∈ B, ∀ z, ∃ᶠ w in 𝓝 z, θ b w ≠ 0) {b₀ : Fin m → ℂ} (hb₀ : b₀ ∈ B) {V : S.Opens}
    {θ₀ : ∀ j, Γ(G.left, G.hom ⁻¹ᵁ V ⊓ L.L.U j)} (hV₀ : ⊤ ≤ y b₀ ⁻¹ᵁ V)
    (hV : ∀ b ∈ B, ⊤ ≤ y b ⁻¹ᵁ V → SpansFibre L (y b) V θ₀)
    {T : Set (Fin m → ℂ)} (hT : ∀ b ∈ T, ∃ fr, IsFibreFrame L (y b) (e b) (θ b) fr) (hcl : b₀ ∈ closure T)
    {θ' : (Fin g → ℂ) → ℂ} (hnz' : ∀ z, ∃ᶠ w in 𝓝 z, θ' w ≠ 0) {fr' : L.L.ι → (Fin g → ℂ) → ℂ}
    (h' : IsFibreFrame L (y b₀) (e b₀) θ' fr') : ∃ fr, IsFibreFrame L (y b₀) (e b₀) (θ b₀) fr := by
  have ne : ∀ {f : (Fin g → ℂ) → ℂ}, (∀ z, ∃ᶠ w in 𝓝 z, f w ≠ 0) → f ≠ 0 := fun h h0 =>
    (h 0).exists.elim fun w hw => hw (congrFun h0 w)
  obtain ⟨a', ha', hr'⟩ := h'.ratio (he b₀ hb₀) (ne hnz') (hV b₀ hb₀ hV₀)
  suffices hloc : ∀ z, ∃ ρ : (Fin g → ℂ) → ℂ, ρ z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ ρ w ∧ ρ w * θ' w = θ b₀ w by
    obtain ⟨ρ, h1, h2, h3⟩ := exists_entire_quotient hnz' hloc
    exact ⟨_, h'.rescale h1 h2 h3⟩
  intro z₀
  obtain ⟨j, hj⟩ := exists_chart_point L (e b₀ z₀)
  obtain ⟨hW, hf⟩ := hol (G.hom ⁻¹ᵁ V ⊓ L.L.U j) (θ₀ j)
  set W := {bz ∈ B ×ˢ (Set.univ : Set (Fin g → ℂ)) | ⊤ ≤ e bz.1 bz.2 ⁻¹ᵁ (G.hom ⁻¹ᵁ V ⊓ L.L.U j)} with hWd
  have mW : ∀ b z, (b, z) ∈ W → b ∈ B ∧ ⊤ ≤ y b ⁻¹ᵁ V ∧ ⊤ ≤ e b z ⁻¹ᵁ L.L.U j := fun b z h =>
    ⟨h.1.1, (mem_chart_iff (he b h.1.1 z) _ _).1 h.2⟩
  have hw : (b₀, z₀) ∈ W := ⟨⟨hb₀, trivial⟩, (mem_chart_iff (he b₀ hb₀ z₀) _ _).2 ⟨hV₀, hj⟩⟩
  have hθW := hd.mono (fun bz h => h.1 : W ⊆ B ×ˢ Set.univ)
  have hS : ∀ b ∈ T, ∃ F : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ F {z | (b, z) ∈ W} ∧ ∀ z, (b, z) ∈ W →
      F z ≠ 0 ∧ F z * θ b z = valAt' (e b z) (G.hom ⁻¹ᵁ V ⊓ L.L.U j) (θ₀ j) := by
    intro b hb
    by_cases hm : b ∈ B ∧ ⊤ ≤ y b ⁻¹ᵁ V
    · obtain ⟨fr, h⟩ := hT b hb
      obtain ⟨a, ha, hr⟩ := h.ratio (he b hm.1) (ne (hnz b hm.1)) (hV b hm.1 hm.2)
      exact ⟨fun z => fr j z * a⁻¹, ((h.1 j).mono fun z hz => (mW b z hz).2.2).mul_const _, fun z hz =>
        ⟨mul_ne_zero (h.2.1 j z (mW b z hz).2.2) (inv_ne_zero ha), hr j z (mW b z hz).2.2⟩⟩
    · exact ⟨0, differentiableOn_const _, fun z hz => absurd ⟨(mW b z hz).1, (mW b z hz).2.1⟩ hm⟩
  have hc : Continuous fun z : Fin g → ℂ => (b₀, z) := by fun_prop
  have hWz : ∀ᶠ z in 𝓝 z₀, (b₀, z) ∈ W := hc.continuousAt.eventually (hW.mem_nhds hw)
  obtain ⟨U₁, G₁, o₁, w₁, -, d₁, q₁⟩ := exists_quotient_closure hW hf hθW (S := T)
    (fun b hb => (hS b hb).imp fun F h => ⟨h.1, fun z hz => (h.2 z hz).2⟩) hw (hnz b₀ hb₀ z₀)
  obtain ⟨U₂, G₂, o₂, w₂, -, d₂, q₂⟩ := exists_quotient_closure hW hθW hf (S := T)
    (fun b hb => (hS b hb).elim fun F h => ⟨fun z => (F z)⁻¹, h.1.inv fun z hz => (h.2 z hz).1, fun z hz => by
      rw [← (h.2 z hz).2, inv_mul_cancel_left₀ (h.2 z hz).1]⟩) hw
    (((hnz' z₀).and_eventually hWz).mono fun z hz => by
      have := (mW _ _ hz.2).2.2
      rw [← hr' j z this]
      exact mul_ne_zero (mul_ne_zero (h'.2.1 j z this) (inv_ne_zero ha')) hz.1)
  have e₁ : ∀ᶠ z in 𝓝 z₀, (b₀, z) ∈ U₁ := hc.continuousAt.eventually (o₁.mem_nhds w₁)
  have e₂ : ∀ᶠ z in 𝓝 z₀, (b₀, z) ∈ U₂ := hc.continuousAt.eventually (o₂.mem_nhds w₂)
  have hι : Differentiable ℂ fun z : Fin g → ℂ => (b₀, z) := by fun_prop
  have s₁ : DifferentiableAt ℂ (fun z => G₁ (b₀, z)) z₀ := (d₁.differentiableAt (o₁.mem_nhds w₁)).comp z₀ (hι z₀)
  have s₂ : ∀ z, (b₀, z) ∈ U₂ → DifferentiableAt ℂ (fun z => G₂ (b₀, z)) z := fun z hz =>
    (d₂.differentiableAt (o₂.mem_nhds hz)).comp z (hι z)
  have one : G₂ (b₀, z₀) * G₁ (b₀, z₀) = 1 := by
    refine tendsto_nhds_unique_of_frequently_eq ((s₂ z₀ w₂).mul s₁).continuousAt tendsto_const_nhds
      (((hnz b₀ hb₀ z₀).and_eventually (e₁.and e₂)).mono fun z hz => mul_right_cancel₀ hz.1 ?_)
    have p₁ := q₁ _ hz.2.1 hcl
    have p₂ := q₂ _ hz.2.2 hcl
    simp only [Pi.mul_apply] at p₁ p₂ ⊢
    rw [_root_.mul_assoc, p₁, p₂, _root_.one_mul]
  refine ⟨fun z => G₂ (b₀, z) * (fr' j z * a'⁻¹),
    mul_ne_zero (left_ne_zero_of_mul_eq_one one) (mul_ne_zero (h'.2.1 j z₀ hj) (inv_ne_zero ha')), ?_⟩
  filter_upwards [e₂, hWz.eventually_nhds] with z hz hz'
  refine ⟨(s₂ z hz).mul (((h'.1 j).differentiableAt (hz'.mono fun w hw => (mW _ _ hw).2.2)).mul_const _), ?_⟩
  rw [_root_.mul_assoc, hr' j z (mW _ _ hz'.self_of_nhds).2.2]
  exact q₂ _ hz hcl
end GlobalTheory.ThetaFamily
