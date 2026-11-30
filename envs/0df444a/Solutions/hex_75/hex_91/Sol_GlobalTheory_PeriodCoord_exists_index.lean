-- Prove2me | solution 1 for GlobalTheory.PeriodCoord.exists_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T19:22:56.867184+00:00
-- url     : https://prove2.me/submissions/ccb57e48-e6e8-4205-8633-35f2b4d2b58a

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnLeftInverse
import Definitions.hex_e2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsPreconnectedBlockUnits
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFinsetOfMemNhds
import Theorems.hex_70.hex_e6.Thm_GlobalTheory_PeriodCoord_conjugate_mem_iff
import Theorems.hex_c4.hex_39.Thm_GlobalTheory_PeriodCoord_card_cmType

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PeriodCoord
noncomputable section
variable {g : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {ty : Fin g → (E →+* ℂ)}
namespace GlobalTheory.PeriodCoord
theorem _root_.solution (hty : IsTypeFn H D.p D.q ty) : ∃ e : Fin D.dim → Fin g × Fin g,
    ∀ i j, ty i (H.rt : E) = H.rt0 → ty j = ComplexEmbedding.conjugate (ty i) → ∃ k, e k = (i, j) := by
  classical
  let I := Σ τ : {τ : E →+* ℂ // τ (H.rt : E) = H.rt0},
    {i // ty i = τ.1} × {j // ty j = ComplexEmbedding.conjugate τ.1}
  have hI : Nat.card I = D.dim := by
    rw [Nat.card_sigma, Finset.sum_congr rfl (g := fun _ => D.p * D.q), Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, card_cmType, Datum.dim, smul_eq_mul, mul_assoc]
    intro τ _
    rw [Nat.card_prod, (hty _).1 τ.2, (hty _).2 fun h => (conjugate_mem_iff H _).1 h τ.2]
  let e : I ≃ Fin D.dim := Finite.equivFinOfCardEq hI
  refine ⟨fun k => ((e.symm k).2.1.1, (e.symm k).2.2.1), fun i j hi hj =>
    ⟨e ⟨⟨ty i, hi⟩, ⟨i, rfl⟩, ⟨j, hj⟩⟩, ?_⟩⟩
  simp only []
  rw [e.symm_apply_apply]
end GlobalTheory.PeriodCoord
