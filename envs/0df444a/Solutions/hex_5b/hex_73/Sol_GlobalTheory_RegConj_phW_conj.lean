-- Prove2me | solution 1 for GlobalTheory.RegConj.phW_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:29:04.428192+00:00
-- url     : https://prove2.me/submissions/89077c13-42b4-4554-a663-dab83c63614d

import Mathlib
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_2a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqConjugateOfIsConjMap
import Definitions.hex_b4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RhoCompConj
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_2d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMetricConjugationInvariant
import Theorems.hex_ee.hex_f3.Thm_GlobalTheory_RegConj_under_eq_of_conj
import Theorems.hex_dc.hex_6f.Thm_GlobalTheory_RegConj_lnRatio_eq_log
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn
import Theorems.hex_31.hex_73.Thm_GlobalTheory_ShFam_mets_conj
import Theorems.hex_9c.hex_b2.Thm_GlobalTheory_TrueGeo_Base_isEqn_eqn
import Theorems.hex_91.hex_c9.Thm_GlobalTheory_TrueGeo_ProjTest_isEqn_eqn
import Theorems.hex_26.hex_83.Thm_GlobalTheory_TrueGeo_isEqn_eqn
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
open Filter Topology GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RegConj
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
namespace GlobalTheory.RegConj
theorem _root_.solution (x : ToroidalCompactificationData s) (Φ : s.Flag) (k : s.Comp) {σ σ' : D.what₂.LL →+* ℂ} (u : D.what₂.Tau → Fin N → ℝ)
    {p : Pts (Φ.C k).Y σ} {p' : Pts (Φ.C k).Y σ'} (e : p'.1 = spMap (starRingEnd ℂ) ≫ p.1) :
    phW (metsOf x Φ) (refMet x Φ) k σ' u p' = phW (metsOf x Φ) (refMet x Φ) k σ u p := by
  have hu := under_eq_of_conj e
  unfold phW
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun r _ => congrArg (_ * ·) ?_)
  have h₁ : p ∈ Var.eqnSet σ (divOf (Φ.C k) (rootExp S r)) (eqn (divOf (Φ.C k) (rootExp S r)) (under p)) :=
    Base.isEqn_eqn _ _
  obtain ⟨hm, h0, -⟩ := mets_conj _ _ _ _ _ _ _ x Φ k σ σ' _ p p' _ e h₁
  rw [lnRatio_eq_log, lnRatio_eq_log, hu, hm none, h0]
end GlobalTheory.RegConj
