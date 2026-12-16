-- Prove2me | solution 2 for GlobalTheory.ThetaTermAdic.decomp
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:39:17.028397+00:00
-- url     : https://prove2.me/submissions/27ffafa4-be86-44de-9a1c-d440603e9cdd

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_9f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdmissibleBaseOfCompleteDvr
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_28.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSeriesTermSmulAddDecompositionStatement
import Definitions.hex_26.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCoeffsTendstoZeroStatement
import Definitions.hex_62.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralGaugeFiniteExtensionStatement
import Definitions.hex_d2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSeriesTermsTorsionPointFiniteAdicCombinatio
import Theorems.hex_39.hex_39.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FrTanAlg_decomp
import Theorems.hex_1c.hex_12.Thm_GlobalTheory_KS_EpsBundle_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaTermAdic
theorem _root_.solution (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (m : ℕ) (hm : 0 < m) :
    ∃ (mu rh : X → X), (Set.range rh).Finite ∧ ∀ χ, χ = m • mu χ + rh χ := by
  classical
  let b := Module.Free.chooseBasis ℤ X
  refine ⟨fun χ => ∑ i, (b.repr χ i / (m:ℤ)) • b i, fun χ => ∑ i, (b.repr χ i % (m:ℤ)) • b i, ?_, ?_⟩
  · apply Set.Finite.subset (Set.finite_range
      (fun v : Module.Free.ChooseBasisIndex ℤ X → Fin m => ∑ i, ((v i : ℕ) : ℤ) • b i))
    rintro _ ⟨χ, rfl⟩
    refine ⟨fun i => ⟨(b.repr χ i % (m:ℤ)).toNat, ?_⟩, ?_⟩
    · have h1 := Int.emod_lt_of_pos (b.repr χ i) (by exact_mod_cast hm : (0:ℤ) < m)
      have h2 := Int.emod_nonneg (b.repr χ i) (by exact_mod_cast hm.ne' : (m:ℤ) ≠ 0)
      generalize b.repr χ i % (m:ℤ) = r at h1 h2 ⊢
      omega
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))]
  · intro χ
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    conv_lhs => rw [← b.sum_repr χ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← natCast_zsmul, smul_smul, ← add_smul, Int.mul_ediv_add_emod]
