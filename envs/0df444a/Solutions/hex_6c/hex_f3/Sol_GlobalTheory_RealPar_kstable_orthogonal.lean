-- Prove2me | solution 1 for GlobalTheory.RealPar.kstable_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:32:12.811262+00:00
-- url     : https://prove2.me/submissions/33a945b0-a66f-4c38-ad1e-ab65883d5a2f

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_15.hex_af.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsGoodFamily
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_ed.hex_66.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TorusWeightVectorIffCartanWeightVectorStatement
import Definitions.hex_2d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLieStatement
import Definitions.hex_bb.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKStableOnOfLieStableFiniteDimStatement
import Definitions.hex_c5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelowStatement
import Definitions.hex_df.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DiscreteSeriesCoverIrreducibleUnitaryStatement
import Definitions.hex_6d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrableStatement
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_9c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroupStatement
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_dc.hex_2b.Thm_Formalism_REAL_maximal_compact_facts
import Theorems.hex_43.hex_52.Thm_GlobalTheory_T_discreteSeries_cover_irreducibleUnitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters Matrix MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.RealPar
variable {p q n : ℕ} {e : Ix p q ≃ Fin n} {ε : Fin n → Bool}
variable {T : GrpData p q} (R : DSRep T) {σ : Matrix (Fin n) (Fin n) ℂ → (R.U.H →L[ℂ] R.U.H)}
namespace GlobalTheory.RealPar
theorem _root_.solution (h : BlockOrd e ε) (hσ : Factors R.U e σ) {S : Submodule ℂ R.U.H} (hS : IsKStableOn ε σ S) :
    IsKStableOn ε σ Sᗮ := by
  obtain ⟨⟨hm, hi, -⟩, -⟩ := GlobalTheory.T.discreteSeries_cover_irreducibleUnitary p q n e ε T R σ h hσ
  intro k hk x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  have hk' := Formalism.REAL.Kset_star ε hk
  have u1 : k ∈ UJset ε := (Formalism.REAL.maximal_compact_facts n ε).1 _ hk
  have u2 : star k ∈ UJset ε := (Formalism.REAL.maximal_compact_facts n ε).1 _ hk'
  have e1 := hm.2 _ u1 _ u2
  rw [Unitary.mul_star_self_of_mem hk.1, hm.1] at e1
  have e2 : y = σ k (σ (star k) y) := congrArg (fun f : R.U.H →L[ℂ] R.U.H => f y) e1
  rw [e2]
  exact ((⟨(σ k : R.U.H →ₗ[ℂ] R.U.H), hi k u1⟩ : R.U.H →ₗᵢ[ℂ] R.U.H).inner_map_map _ _).trans (hx _ (hS _ hk' y hy))
end GlobalTheory.RealPar
