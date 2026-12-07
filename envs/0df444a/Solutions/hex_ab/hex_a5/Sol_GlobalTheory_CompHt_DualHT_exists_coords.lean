-- Prove2me | solution 1 for GlobalTheory.CompHt.DualHT.exists_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:56:23.411484+00:00
-- url     : https://prove2.me/submissions/ca9a2d85-836a-42d5-bc68-f4a5be1417be

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteDualNumber
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilCharSurjectiveAndMapRangeAl
import Definitions.hex_53.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeSpan
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_07.hex_ef.Thm_GlobalTheory_HTLat_OmegaRank_exists_lieEquiv
import Theorems.hex_8a.hex_e6.Thm_GlobalTheory_HTLat_OmegaRank_exists_param
import Theorems.hex_81.hex_0b.Thm_GlobalTheory_HTLat_OmegaRank_smoothDim_model
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.DualHT
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v O Λ)
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
namespace GlobalTheory.CompHt.DualHT
theorem _root_.solution : ∃ (n : ℕ) (e : (Fin n → O) ≃ LieG P.Gt),
    (∀ x y, e (x + y) = lieAdd (e x) (e y)) ∧ ∀ (a : O) x, e (a • x) = AvDefs.lieScale P.Gt a (e x) := by
  haveI := P.isLocalRing
  obtain ⟨e, h₁, h₂⟩ := OmegaRank.exists_param P.G (OmegaRank.smoothDim_model P)
  obtain ⟨e', h₃, h₄⟩ := OmegaRank.exists_lieEquiv P
  exact ⟨_, e.trans e', fun x y => Subtype.ext (h₃ _ _ _ (h₁ x y)),
    fun a x => Subtype.ext (h₄ a _ _ (h₂ a x))⟩
end GlobalTheory.CompHt.DualHT
