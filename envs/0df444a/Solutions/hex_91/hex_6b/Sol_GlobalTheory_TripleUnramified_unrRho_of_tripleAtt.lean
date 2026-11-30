-- Prove2me | solution 1 for GlobalTheory.TripleUnramified.unrRho_of_tripleAtt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:08:50.260691+00:00
-- url     : https://prove2.me/submissions/837333f2-fc8e-464f-b03b-709f0e500af5

import Mathlib
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOfAttached
import Theorems.hex_d4.hex_38.Thm_GlobalTheory_TripleUnramified_conj_mem_Ine_of_smul
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TripleUnramified
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open scoped Pointwise
namespace GlobalTheory.TripleUnramified
theorem _root_.solution : ∀ (D : D7) (bkP : BlochKatoReduction.BK D) (i : D.ntw.Tw) (s : D.ntw.Sig i),
    TripleAtt D.naut bkP i s → UnrRho i s := by
  intro D bkP i s h v hvl hvg A hA σ hσ
  obtain ⟨ι, π₁, π, h1, -, hrow, -⟩ := h

  have hunr := h1.unr v hvl (hrow.unr₁ v hvg)

  obtain ⟨g, rfl⟩ := exists_smul_eq_of_isPlaceOver (D.nd.plOm.2 v) hA
  have h0 := hunr _ (conj_mem_Ine_of_smul hσ)
  have hs : σ = g * (g⁻¹ * σ * g) * g⁻¹ := by group
  rw [hs, map_mul, map_mul, h0, mul_one, ← map_mul, mul_inv_cancel, map_one]
end GlobalTheory.TripleUnramified
