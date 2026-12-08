-- Prove2me | solution 1 for GlobalTheory.CuspQuot.eq_zero_of_mem_weakIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:05:56.256555+00:00
-- url     : https://prove2.me/submissions/becfd6d4-5357-45e6-a94b-6796148e0ac4

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_39.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousSplitCentre
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Theorems.hex_63.hex_ec.Thm_GlobalTheory_CuspQuot_continuous_smoothing
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_22.hex_f0.Thm_GlobalTheory_CuspRep_val_mem_invSet
import Theorems.hex_df.hex_3e.Thm_GlobalTheory_OpTrace_IsTraceClass_comp_left
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Topology Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped ContDiff InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CuspQuot
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (μ : Measure (GA E a)) [μ.IsHaarMeasure]
variable {μ} [μ.IsMulRightInvariant] {S : Submodule ℂ (L2 (latticeGL E a) μ)}
variable [IsFiniteMeasure (GlobalTheory.AutomorphicL2Unitary.quotMeasure (latticeGL E a) μ)]
omit [μ.IsMulRightInvariant] [IsFiniteMeasure (GlobalTheory.AutomorphicL2Unitary.quotMeasure (latticeGL E a) μ)]
namespace GlobalTheory.CuspQuot
theorem _root_.solution {φ : Sm E a} (hφ : Continuous φ.1) {C : ℝ} (hC : ∀ g, ‖φ.1 g‖ ≤ C)
    (h : φ ∈ weakIn μ S) (h' : φ ∈ weakIn μ Sᗮ) : φ = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  let ν : Measure (Lie E a) := Measure.addHaar
  have h1 := isOpen_invSet.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := ν) (f := chart φ.1 x)
    ((φ.2 x).continuousOn.locallyIntegrableOn isOpen_invSet.measurableSet) fun β b1 b2 b3 => by
      have hα : IsTest (invSet E a) fun y => (β y : ℂ) :=
        ⟨Complex.ofRealCLM.contDiff.comp b1, b2.comp_left (g := Complex.ofReal) rfl,
          (tsupport_comp_subset (g := Complex.ofReal) rfl β).trans b3⟩
      obtain ⟨F, h1, e⟩ := h ν inferInstance _ hα
      obtain ⟨F', h2, e'⟩ := h' ν inferInstance _ hα
      obtain rfl : F = F' := l2DiscreteQuotient_ext_iff_lift_ae_eq.2 (e.trans e'.symm)
      obtain rfl : F = 0 := inner_self_eq_zero.1 (h2 F h1)
      have := (Continuous.ae_eq_iff_eq μ (continuous_smoothing ν hα hφ hC) continuous_zero).1
        (e.symm.trans (ae_quotMeasure_iff.1 (Lp.coeFn_zero ℂ 2 _)))
      exact congrFun this x
  have h2 : Set.EqOn (chart φ.1 x) 0 (invSet E a) :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' isOpen_invSet.measurableSet).2 h1) isOpen_invSet
      (φ.2 x).continuousOn continuousOn_const
  have h3 := (chart_val φ.1 x 1).symm.trans (h2 (val_mem_invSet 1))
  rwa [map_one, mul_one] at h3
end GlobalTheory.CuspQuot
