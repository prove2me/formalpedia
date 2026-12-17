-- Prove2me | solution 1 for GlobalTheory.ShFam.IsBdOf.met_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:07:47.042576+00:00
-- url     : https://prove2.me/submissions/18a2aeee-a156-4c83-8bf1-8072169088e6

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_9e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMoebZero
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtEqOfPtOfFrameEq
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Theorems.hex_31.hex_6f.Thm_GlobalTheory_ShFam_isUnit_coOm
import Theorems.hex_81.hex_09.Thm_GlobalTheory_ShFam_isUnit_coW
import Theorems.hex_82.hex_83.Thm_GlobalTheory_ShFam_FinalTheorems_p0_eq
import Theorems.hex_e6.hex_08.Thm_GlobalTheory_ShFam_FinalTheorems_zOf_frameOver
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ShFam
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A}
variable {s : FinalTheorems S κ} (x : ToroidalCompactificationData s) (L : CmList A)
open GlobalTheory.ShFam.IsBdOf
variable {x L} {B B' : s.Bd L} (h : IsBdOf x L B) (k : s.Comp) {z : Pt D.what₂.Tau j (N - j)}
include h
namespace GlobalTheory.ShFam.IsBdOf
theorem _root_.solution (hz : z ∈ DomI D.what₂.Tau j (N - j)) (t : D.what₂.Tau) :
    (B k).metW z t = x.metW L k z t ∧ (B k).metOm z t = x.metOm L k z t := by
  have key : ∀ {n : Type} [Fintype n] [DecidableEq n] {T M G : Matrix n n ℂ}, IsUnit T.det →
      Tᴴ * M * T = G → M = (T⁻¹)ᴴ * G * T⁻¹ := fun hT e => by
    rw [← e, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hT, ← Matrix.mul_assoc, ← conjTranspose_mul,
      mul_nonsing_inv _ hT, conjTranspose_one, Matrix.one_mul]
  have h1 := h.metW k (s.frameOver L k z) t
  have h2 := h.metOm k (s.frameOver L k z) t
  rw [s.zOf_frameOver L k hz] at h1 h2
  exact ⟨key (isUnit_coW _ _ (s.p0_eq k) (s.frameOver L k z).2 _) h1,
    key (isUnit_coOm _ _ (s.p0_eq k) (s.frameOver L k z).2 _) h2⟩
end GlobalTheory.ShFam.IsBdOf
