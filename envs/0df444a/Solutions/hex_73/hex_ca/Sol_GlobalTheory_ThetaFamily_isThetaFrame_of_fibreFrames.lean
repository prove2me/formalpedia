-- Prove2me | solution 1 for GlobalTheory.ThetaFamily.isThetaFrame_of_fibreFrames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:23:18.842833+00:00
-- url     : https://prove2.me/submissions/1ade5caf-85eb-437e-aeef-8455843a19f3

import Mathlib
import Definitions.hex_1c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOfFiniteOfClosedFibres
import Definitions.hex_cc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsValuesLineFibre
import Definitions.hex_9d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFibreFrameOfMemClosure
import Theorems.hex_d9.hex_24.Thm_GlobalTheory_ThetaFamily_exists_chart_point
import Theorems.hex_f9.hex_50.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_ratio
import Theorems.hex_6c.hex_94.Thm_GlobalTheory_ThetaFamily_mem_chart_iff
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_differentiableOn_quotient_of_differentiableOn_slice
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution (he : ∀ b ∈ B, ∀ z, e b z ≫ G.hom = y b) (he0 : ∀ b ∈ B, e b 0 = y b ≫ eSec G)
    (holy : IsHolTo B y) (hol : IsHolTo (B ×ˢ Set.univ) (fun bz : (Fin m → ℂ) × (Fin g → ℂ) => e bz.1 bz.2))
    (hd : DifferentiableOn ℂ (fun bz : (Fin m → ℂ) × (Fin g → ℂ) => θ bz.1 bz.2) (B ×ˢ Set.univ))
    (hnz : ∀ b ∈ B, ∀ z, ∃ᶠ w in 𝓝 z, θ b w ≠ 0)
    (hsec : ∀ b₀ ∈ B, ∃ (V : S.Opens) (θ₀ : ∀ j, Γ(G.left, G.hom ⁻¹ᵁ V ⊓ L.L.U j)), ⊤ ≤ y b₀ ⁻¹ᵁ V ∧
      ∀ b ∈ B, ⊤ ≤ y b ⁻¹ᵁ V → SpansFibre L (y b) V θ₀)
    (hT : ∀ b ∈ B, ∃ fr, IsFibreFrame L (y b) (e b) (θ b) fr) : IsThetaFrame L B y e θ := by
  choose! fr hfr using hT
  refine ⟨fun j bz => fr bz.1 j bz.2, fun j w hw => ?_, fun j b z hb => (hfr b hb).2.1 j z,
    fun j j' b z hb => (hfr b hb).2.2.1 j j' z, fun j b hb => (hfr b hb).2.2.2.1 j, fun b hb => (hfr b hb).2.2.2.2⟩
  obtain ⟨b₀, z₀⟩ := w
  obtain ⟨hb₀, hj⟩ : b₀ ∈ B ∧ ⊤ ≤ e b₀ z₀ ⁻¹ᵁ L.L.U j := hw
  obtain ⟨V, θ₀, hV₀, hV⟩ := hsec b₀ hb₀
  have ex : ∀ b, b ∈ B ∧ ⊤ ≤ y b ⁻¹ᵁ V → ∃ a : ℂ, a ≠ 0 ∧ ∀ j z, ⊤ ≤ e b z ⁻¹ᵁ L.L.U j →
      fr b j z * a⁻¹ * θ b z = valAt' (e b z) (G.hom ⁻¹ᵁ V ⊓ L.L.U j) (θ₀ j) := fun b hb =>
    (hfr b hb.1).ratio (he b hb.1) (fun h0 => (hnz b hb.1 0).exists.elim fun w hw => hw (congrFun h0 w)) (hV b hb.1 hb.2)
  choose! a ha hr using ex
  have hF : ∀ k z, ⊤ ≤ e b₀ z ⁻¹ᵁ L.L.U k →
      DifferentiableAt ℂ (fun bz : (Fin m → ℂ) × (Fin g → ℂ) => fr bz.1 k bz.2 * (a bz.1)⁻¹) (b₀, z) := by
    intro k z hk
    obtain ⟨hW, hf⟩ := hol (G.hom ⁻¹ᵁ V ⊓ L.L.U k) (θ₀ k)
    set W := {bz ∈ B ×ˢ (Set.univ : Set (Fin g → ℂ)) | ⊤ ≤ e bz.1 bz.2 ⁻¹ᵁ (G.hom ⁻¹ᵁ V ⊓ L.L.U k)} with hWd
    have mW : ∀ b z, (b, z) ∈ W → (b ∈ B ∧ ⊤ ≤ y b ⁻¹ᵁ V) ∧ ⊤ ≤ e b z ⁻¹ᵁ L.L.U k := fun b z h =>
      and_assoc.2 ⟨h.1.1, (mem_chart_iff (he b h.1.1 z) _ _).1 h.2⟩
    have hw : (b₀, z) ∈ W := ⟨⟨hb₀, trivial⟩, (mem_chart_iff (he b₀ hb₀ z) _ _).2 ⟨hV₀, hk⟩⟩
    refine (differentiableOn_quotient_of_differentiableOn_slice _ _ W _ _ _ hW hf (hd.mono fun bz h => h.1)
      (fun w hw => hr _ (mW _ _ hw).1 k _ (mW _ _ hw).2) (fun b => ?_)
      (fun w hw => hnz _ hw.1.1 _)).differentiableAt (hW.mem_nhds hw)
    by_cases hb : b ∈ B
    · exact (((hfr b hb).1 k).mono fun z hz => (mW b z hz).2).mul_const (a b)⁻¹
    · exact fun z hz => absurd hz.1.1 hb
  obtain ⟨k, hk⟩ := exists_chart_point L (e b₀ 0)
  obtain ⟨hO, hρ⟩ := holy ((L.L.pull (eSec G)).U (fun _ => k)) (L.rig.s (fun _ => k)).val
  have mO : ∀ b ∈ B, ⊤ ≤ y b ⁻¹ᵁ ((L.L.pull (eSec G)).U (fun _ => k)) ↔ ⊤ ≤ e b 0 ⁻¹ᵁ L.L.U k := fun b hb => by
    rw [he0 b hb, top_le_preimage_iff_mem, top_le_preimage_iff_mem]
    exact mem_pull
  have nO := hO.mem_nhds (⟨hb₀, (mO b₀ hb₀).2 hk⟩ : b₀ ∈ {b ∈ B | ⊤ ≤ y b ⁻¹ᵁ ((L.L.pull (eSec G)).U (fun _ => k))})
  have nV := (holy V 0).1.mem_nhds (⟨hb₀, hV₀⟩ : b₀ ∈ {b ∈ B | ⊤ ≤ y b ⁻¹ᵁ V})
  have hι : Differentiable ℂ fun b : Fin m → ℂ => (b, (0 : Fin g → ℂ)) := by fun_prop
  have d0 : DifferentiableAt ℂ (fun b => fr b k 0 * (a b)⁻¹) b₀ :=
    DifferentiableAt.comp (f := fun b : Fin m → ℂ => (b, (0 : Fin g → ℂ))) b₀ (hF k 0 hk) (hι b₀)
  have da : DifferentiableAt ℂ a b₀ := by
    refine ((hρ.differentiableAt nO).mul (d0.inv (mul_ne_zero ((hfr b₀ hb₀).2.1 k 0 hk)
      (inv_ne_zero (ha b₀ ⟨hb₀, hV₀⟩))))).congr_of_eventuallyEq ?_
    filter_upwards [nO, nV] with b h1 h2
    have h3 := (mO b h1.1).1 h1.2
    have h4 := (hfr b h1.1).2.1 k 0 h3
    have h5 := ha b h2
    refine Eq.trans ?_ (congrArg (· * (fr b k 0 * (a b)⁻¹)⁻¹) ((hfr b h1.1).2.2.2.1 k h3))
    field_simp
  refine (((hF j z₀ hj).mul (da.comp (b₀, z₀) differentiableAt_fst)).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(continuous_fst.continuousAt (x := (b₀, z₀))).preimage_mem_nhds nV] with bz h
  exact (inv_mul_cancel_right₀ (ha _ h) _).symm
end GlobalTheory.ThetaFamily
