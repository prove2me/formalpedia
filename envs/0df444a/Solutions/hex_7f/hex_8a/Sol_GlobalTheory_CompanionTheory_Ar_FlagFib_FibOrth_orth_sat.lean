-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagFib.FibOrth.orth_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:40:24.512142+00:00
-- url     : https://prove2.me/submissions/ad2cc8df-8a63-4072-9e9b-27e4778b290f

import Mathlib
import Definitions.hex_65.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSubFibreSubFib
import Definitions.hex_ae.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitNatCastStalk
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_70.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsConstStalk
import Definitions.hex_26.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankFiniteFlatTorsionSubschemeEqCardPoints
import Definitions.hex_93.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtEigen
import Definitions.hex_39.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OrthogonalMetricHermitianBundle
import Theorems.hex_b4.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_FlagFib_FibOrth_one_tmul_smul
import Theorems.hex_e0.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_FlagFib_FibOrth_core_span
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagFib GlobalTheory.CompanionTheory.Ar.FlagFib.FibOrth
open GroundTheory.Heights₂.Heights LieTangent
variable {L : Type} [Field L]
variable [NumberField L]
namespace GlobalTheory.CompanionTheory.Ar.FlagFib.FibOrth
theorem _root_.solution (B : HermitianBundle.{0} L) (σ : L →+* ℂ) (A A' : Set B.carrier)
    (h : ∀ x ∈ A, ∀ x' ∈ A',
      (B.metric.form σ).inner ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] x) ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] x') = 0)
    (x x' : B.carrier) (a a' : 𝓞 L) (ha : a ≠ 0) (ha' : a' ≠ 0) (hx : a • x ∈ Submodule.span (𝓞 L) A)
    (hx' : a' • x' ∈ Submodule.span (𝓞 L) A') :
    (B.metric.form σ).inner ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] x) ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] x') = 0 := by
  let f : B.carrier →+ Fibre σ B.carrier :=
    { toFun := fun x => (1 : ComplexAt σ) ⊗ₜ[𝓞 L] x
      map_zero' := TensorProduct.tmul_zero _ _
      map_add' := fun x y => TensorProduct.tmul_add _ _ _ }
  have key := core_span (B.metric.form σ) f (fun r : 𝓞 L => σ (r : L)) (fun r x => one_tmul_smul σ r x) A A' h _ hx _ hx'
  let c : PreInnerProductSpace.Core ℂ (Fibre σ B.carrier) := (B.metric.form σ).toCore
  have ne : ∀ b : 𝓞 L, b ≠ 0 → σ (b : L) ≠ 0 := fun b hb =>
    (map_ne_zero σ).2 (by simpa using hb)
  have e : (B.metric.form σ).inner (f (a • x)) (f (a' • x')) =
      (starRingEnd ℂ) (σ (a : L)) * (σ (a' : L) * (B.metric.form σ).inner (f x) (f x')) := by
    rw [show f (a • x) = σ (a : L) • f x from one_tmul_smul σ a x,
      show f (a' • x') = σ (a' : L) • f x' from one_tmul_smul σ a' x']
    exact (InnerProductSpace.Core.inner_smul_left _ _).trans
      (congrArg _ (InnerProductSpace.Core.inner_smul_right _ _))
  rw [e] at key
  have h1 : (starRingEnd ℂ) (σ (a : L)) ≠ 0 := (map_ne_zero _).2 (ne a ha)
  exact (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left h1)).resolve_left (ne a' ha')
end GlobalTheory.CompanionTheory.Ar.FlagFib.FibOrth
