-- Prove2me | solution 1 for GlobalTheory.ArchRec.JointTransfer.isHarm_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:40:15.019776+00:00
-- url     : https://prove2.me/submissions/9a5cfef0-ca72-476e-8942-6b17820703d7

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_40.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockJointHarmonicVectorsIffPolynomials
import Theorems.hex_17.hex_f9.Thm_GlobalTheory_ArchRec_JointTransfer_trace_eq_zero_of_isPC
import Theorems.hex_1f.hex_af.Thm_GlobalTheory_ArchRec_JointTransfer_anticomm_iff
import Theorems.hex_5d.hex_ed.Thm_GlobalTheory_ArchRec_JointTransfer_conj_anticomm_iff
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
noncomputable section
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.JointTransfer
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {τ : D.what₂.Tau} {ι σ Z : Type}
  {A : Mn V.rank → (Z → ℂ) → (Z → ℂ)} {pt : MvPolynomial ι ℂ → (Z → ℂ)}
  {κ : MvPolynomial ι ℂ ≃ₗ[ℂ] MvPolynomial σ ℂ} {p q : ℕ} {a : Mat p q →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ)}
  {c : ℚ} {br : Bool} {e : Ix p q ≃ Fin V.rank}
namespace GlobalTheory.ArchRec.JointTransfer
theorem _root_.solution (hs : SignCompat (M.ε τ) e) (hl : phiFr (M.fr τ) br e '' upq p q = lieAt V τ)
    (hA : Side A pt κ (phiFr (M.fr τ) br e) c a) (hκ : Graded κ) (d : ℕ) (P : MvPolynomial ι ℂ) :
    IsHarm M τ A pt d P ↔ (κ P).IsHomogeneous d ∧ ∀ Y ∈ pR p q, (a Y (κ P)).IsHomogeneous (d + 2) := by
  refine and_congr (hκ d P).symm ?_
  rw [← hl, Set.forall_mem_image]
  constructor
  · intro h Y hY
    obtain ⟨P', h1, h2⟩ := h hY.1 (by
      rw [cart, phiFr, conj_anticomm_iff (M.fr_unit τ), anticomm_iff hs]; exact hY.2)
    rw [hA.der Y hY.1, trace_eq_zero_of_isPC hY.2, mul_zero, zero_smul, add_zero] at h1
    rw [← h1]
    exact (hκ _ _).2 h2
  · intro h Y hY hc
    rw [cart, phiFr, conj_anticomm_iff (M.fr_unit τ), anticomm_iff hs] at hc
    refine ⟨κ.symm (a Y (κ P)), ?_, ?_⟩
    · rw [hA.der Y hY, trace_eq_zero_of_isPC hc, mul_zero, zero_smul, add_zero, κ.apply_symm_apply]
    · rw [← hκ, κ.apply_symm_apply]
      exact h Y ⟨hY, hc⟩
end GlobalTheory.ArchRec.JointTransfer
