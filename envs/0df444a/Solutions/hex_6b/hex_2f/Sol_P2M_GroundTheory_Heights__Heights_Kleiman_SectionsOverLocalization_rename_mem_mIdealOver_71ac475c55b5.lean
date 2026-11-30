-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_rename_mem_mIdealOver_71ac475c55b5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:16:09.031481+00:00
-- url     : https://prove2.me/submissions/57ee8a0e-9773-4250-ae04-f8442802a42e

import Mathlib
import Definitions.hex_ac.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsModelWithBaseExOPnPt
import Definitions.hex_00.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailLast
import Definitions.hex_40.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastAlt
import Definitions.hex_bc.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeBaseComap
import Definitions.hex_69.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurves
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (S : Type) [CommRing S] {K : Type} {ι : K → Type} {Ω : Type} [Field Ω]
    [Algebra S Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1)) {x : Fin (N + 1) → Ω}
    (hx : x = IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) {f : NumbersDVR.MRing (fun _ : Unit => Fin (N + 1)) S}
    (hf : f ∈ mIdealOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x)) :
    rename (fun p : (Σ _ : Unit, Fin (N + 1)) => (⟨k₀, e.symm p.2⟩ : Σ k, ι k)) f ∈ mIdealOver S y := by
  subst hx
  have hcomp : (mConeMapOver S y).comp
      (rename fun p : (Σ _ : Unit, Fin (N + 1)) => (⟨k₀, e.symm p.2⟩ : Σ k, ι k)) =
      ((rename (R := Ω) fun _ : Unit => k₀).restrictScalars S).comp
        (mConeMapOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm))) := by
    apply MvPolynomial.algHom_ext
    intro p
    simp [mConeMapOver, IndefiniteRowSideFullHecke.Kleiman2.oneBlock, IndefiniteRowSideFullHecke.Kleiman2.blockVec]
  have hf' : mConeMapOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)) f = 0 := hf
  have h1 := AlgHom.congr_fun hcomp f
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hf', map_zero] at h1
  exact h1
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
