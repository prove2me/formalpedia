-- Prove2me | solution 1 for GlobalTheory.HomogCob.coeff_swap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:56:18.392113+00:00
-- url     : https://prove2.me/submissions/7db7f96b-1c68-4428-92c6-423bfcf703e9

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous
import Theorems.hex_06.hex_8b.Thm_GlobalTheory_HomogCob_prod_X_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HomogCob
variable {R : Type} [CommRing R]
namespace GlobalTheory.HomogCob
theorem _root_.solution (d : ℕ) (c : MvPowerSeries (Fin d ⊕ Fin d) R) (γ : Fin d ⊕ Fin d →₀ ℕ) :
    coeff γ (swap c) = coeff (γ.mapDomain Sum.swap) c := by
  classical
  have ha : (Sum.elim (fun i => (X (Sum.inr i) : MvPowerSeries (Fin d ⊕ Fin d) R))
      (fun i => X (Sum.inl i))) = fun s => X (Sum.swap s) := by
    funext s; rcases s with s | s <;> rfl
  have hs : HasSubst (fun s : Fin d ⊕ Fin d => (X (Sum.swap s) : MvPowerSeries (Fin d ⊕ Fin d) R)) :=
    hasSubst_of_constantCoeff_zero fun s => constantCoeff_X _
  unfold swap at2
  rw [ha, coeff_subst hs]
  simp_rw [prod_X_map, coeff_monomial]
  rw [finsum_eq_single _ (γ.mapDomain Sum.swap)]
  · rw [← Finsupp.mapDomain_comp, Sum.swap_swap_eq, Finsupp.mapDomain_id, if_pos rfl, smul_eq_mul,
      mul_one]
  · intro δ hδ
    rw [if_neg, smul_zero]
    rintro rfl
    apply hδ
    rw [← Finsupp.mapDomain_comp, Sum.swap_swap_eq, Finsupp.mapDomain_id]
end GlobalTheory.HomogCob
