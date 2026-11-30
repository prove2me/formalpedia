-- Prove2me | solution 1 for GlobalTheory.WeakTop.eventually_coeff_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:56:17.483297+00:00
-- url     : https://prove2.me/submissions/34158028-5b45-4f62-b0e2-6ccbcf0759d2

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Theorems.hex_83.hex_3d.Thm_GlobalTheory_Cyc_IsActC_continuous_orbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology TensorProduct
open GlobalTheory GlobalTheory.WeakTop
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
namespace GlobalTheory.WeakTop
theorem _root_.solution (AI : LocAinf l P) (x : OCb l) (n : ℕ) (g₀ : GQ l) :
    ∀ᶠ g in 𝓝 g₀, PreTilt.coeff n (AI.actT g x) = PreTilt.coeff n (AI.actT g₀ x) := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
  have hc := GlobalTheory.Cyc.IsActC.continuous_orbit l AI.actC ⟨AI.actC_ext, AI.actC_norm⟩
    (y : PadicComplex l)
  have hl : ((l : ℕ) : PadicComplex l) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  obtain ⟨y₀, hy₀, e₀⟩ := AI.actT_coeff g₀ x n y hy.symm
  filter_upwards [hc.continuousAt (x := g₀) (Metric.ball_mem_nhds _ (norm_pos_iff.2 hl))] with g hg
  obtain ⟨y₁, hy₁, e₁⟩ := AI.actT_coeff g x n y hy.symm
  rw [e₀, e₁, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    ← (PadicComplexInt.integers l).le_iff_dvd]
  have hg' : ‖(y₁ : PadicComplex l) - y₀‖ ≤ ‖((l : ℕ) : PadicComplex l)‖ := by
    rw [hy₀, hy₁, ← dist_eq_norm]
    exact le_of_lt hg
  rw [map_natCast, map_sub]
  rw [PadicComplex.norm_eq_norm, PadicComplex.norm_eq_norm, Valuation.norm_def, Valuation.norm_def,
    NNReal.coe_le_coe, (Valuation.RankOne.strictMono _).le_iff_le, Valuation.restrict_le_iff] at hg'
  exact hg'
end GlobalTheory.WeakTop
