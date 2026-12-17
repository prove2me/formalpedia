-- Prove2me | solution 1 for GlobalTheory.HTIndex.isIndexRel_of_hasSigFrames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:12:43.644348+00:00
-- url     : https://prove2.me/submissions/08ec88d0-8aeb-4c7c-b503-e6010d9e155d

import Mathlib
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLatTQuotPure
import Definitions.hex_47.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSigFramesPatPoint
import Definitions.hex_c7.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPointGaussian
import Definitions.hex_a4.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndexRelOfHasSigFrames
import Theorems.hex_af.hex_8d.Thm_GlobalTheory_HTIndex_index_points
import Theorems.hex_7b.hex_d4.Thm_GlobalTheory_HTIndex_eigW_of_hasSigFrames
import Theorems.hex_23.hex_45.Thm_GlobalTheory_HTIndex_map_mem_eigW
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_8c.hex_85.Thm_GlobalTheory_Conormal_map_eq_zero
import Theorems.hex_0b.hex_fe.Thm_GlobalTheory_GramAt_gram_det
import Theorems.hex_27.hex_7e.Thm_GlobalTheory_HTLat_algebraMap_embO
import Theorems.hex_08.hex_ed.Thm_GlobalTheory_HTLat_isSplitting_embO
import Theorems.hex_24.hex_1c.Thm_GlobalTheory_IndexIdeal_exists_basis_latTQuot_pure
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_6f.Thm_GlobalTheory_PointMap_patV_mem_latTSub
import Theorems.hex_b5.hex_e5.Thm_GlobalTheory_PointMap_patV_mem_wRec
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_5a.hex_59.Thm_ReciprocityTheory_PGsh_b4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.IndexIdeal
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.HTIndex
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CM GlobalTheory.FlatCM GlobalTheory.PointMap GlobalTheory.GramAt GlobalTheory.PointSig
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
  {ρ : 𝓞 K} {σ₁ : K →+* ℂ} {p q : ℕ}
variable {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C ℝ≥0} {O : Type}
  [CommRing O] [Algebra O C] [Fact ¬IsUnit (ℓ : O)] [IsAdicComplete (Ideal.span {(ℓ : O)}) O] [Algebra ℤ_[ℓ] O]
  [Algebra ℤ_[ℓ] C] [IsScalarTower ℤ_[ℓ] O C]
variable (hv : v.Integers O) (ε : Eps ℓ C) (i : K →+* C) (X : CMObj H K ρ σ₁ p q)
variable {gP : Matrix (Fin p) (Fin p) (𝓞 E)} {gQ : Matrix (Fin q) (Fin q) (𝓞 E)}
open Classical
namespace GlobalTheory.HTIndex
theorem _root_.solution (h : IsGram X gP gQ) (τ : E →+* C) : letI := H.starRing
    HasSigFrames (pointB hv ε i X) H.rt τ p q → HasSigFrames (pointA hv ε i X true) H.rt τ 1 0 →
    HasSigFrames (pointA hv ε i X false) H.rt τ 0 1 → ∀ I : Ideal O,
    HasIndex C (p + q) ((pointB hv ε i X).latTQuot (σ := fun φ : E →+* C => embO hv φ) (isSplitting_embO hv) τ)
      (quotImage hv ε i X (σ := fun φ : E →+* C => embO hv φ) (isSplitting_embO hv) τ) I →
    IsIndexRel hv ε i X τ I (embO hv τ gQ.det) := by
  letI := H.starRing
  intro hB hP hQ I hI
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := eigW_of_hasSigFrames hB
  obtain ⟨⟨p1, p2⟩, -⟩ := eigW_of_hasSigFrames hP
  obtain ⟨-, q1, q2⟩ := eigW_of_hasSigFrames hQ
  obtain ⟨y, -, hy⟩ := exists_basis_latTQuot_pure hv ε i X (σ := fun φ : E →+* C => embO hv φ)
    (isSplitting_embO hv) τ true
  obtain ⟨y', -, hy'⟩ := exists_basis_latTQuot_pure hv ε i X (σ := fun φ : E →+* C => embO hv φ)
    (isSplitting_embO hv) τ false
  rw [Set.range_unique] at hy hy'
  refine index_points (σ := fun φ : E →+* C => embO hv φ) (isSplitting_embO hv) τ (A := pointA hv ε i X true)
    (A' := pointA hv ε i X false) (B := pointB hv ε i X) (phiVP hv ε i X) (phiVQ hv ε i X) hI hy hy' p1 q1 b1 b3
    (fun a => map_mem_eigW _ p2 b2 (patV_mem_wRec (T := X.A true) hv ε i (X.lin (.inl a)) _))
    (fun a => map_mem_eigW _ q2 b4 (patV_mem_wRec (T := X.A false) hv ε i (X.lin (.inr a)) _))
    (fun a => patV_mem_latTSub (T := X.A false) hv ε i (X.lin (.inr a)) _) (fun h0 => (gram_det X h).2.1 ?_)
    (gram_V hv ε i X h).2.1 (gram_V hv ε i X h).2.2
  have h1 := algebraMap_embO hv τ gQ.det
  rw [show embO hv τ gQ.det = 0 from h0, map_zero, eq_comm, map_eq_zero] at h1
  exact RingOfIntegers.coe_injective h1
end GlobalTheory.HTIndex
