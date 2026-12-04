-- Prove2me | solution 1 for GlobalTheory.HomogCob.coeff_cob2_addLaw_eq_zero_of_degree_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:04:10.691489+00:00
-- url     : https://prove2.me/submissions/21602ec2-dfe7-42da-8d3e-c121446c4c9a

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous
import Theorems.hex_96.hex_93.Thm_GlobalTheory_HomogCob_hom_subst
import Theorems.hex_23.hex_0f.Thm_GlobalTheory_HomogCob_hom_X
import Theorems.hex_71.hex_ed.Thm_GlobalTheory_HomogCob_hom_add
import Theorems.hex_19.hex_be.Thm_GlobalTheory_HomogCob_hom_sub
import Theorems.hex_ba.hex_0e.Thm_GlobalTheory_HomogCob_hom_addLaw
import Theorems.hex_64.hex_fa.Thm_GlobalTheory_HomogCob_hom_elim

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
theorem _root_.solution (d N : ℕ) (c : MvPowerSeries (Fin d ⊕ Fin d) R)
    (hc : ∀ α : Fin d ⊕ Fin d →₀ ℕ, α.degree ≠ N → coeff α c = 0) :
    ∀ γ : Fin d ⊕ (Fin d ⊕ Fin d) →₀ ℕ, γ.degree ≠ N → coeff γ (cob2 (addLaw R d) c) = 0 := by
  have h1 : ∀ s, ∀ e : Fin d ⊕ (Fin d ⊕ Fin d) →₀ ℕ, e.degree ≠ 1 → coeff e (x1 (R := R) s) = 0 :=
    fun s => hom_X _
  have h2 : ∀ s, ∀ e : Fin d ⊕ (Fin d ⊕ Fin d) →₀ ℕ, e.degree ≠ 1 → coeff e (x2 (R := R) s) = 0 :=
    fun s => hom_X _
  have h3 : ∀ s, ∀ e : Fin d ⊕ (Fin d ⊕ Fin d) →₀ ℕ, e.degree ≠ 1 → coeff e (x3 (R := R) s) = 0 :=
    fun s => hom_X _
  have hop : ∀ {u v : Fin d → MvPowerSeries (Fin d ⊕ (Fin d ⊕ Fin d)) R},
      (∀ s, ∀ e : Fin d ⊕ (Fin d ⊕ Fin d) →₀ ℕ, e.degree ≠ 1 → coeff e (u s) = 0) →
      (∀ s, ∀ e : Fin d ⊕ (Fin d ⊕ Fin d) →₀ ℕ, e.degree ≠ 1 → coeff e (v s) = 0) →
      ∀ s, ∀ e : Fin d ⊕ (Fin d ⊕ Fin d) →₀ ℕ, e.degree ≠ 1 → coeff e (op (addLaw R d) u v s) = 0 :=
    fun hu hv s => hom_subst (hom_elim hu hv) (hom_addLaw d s)
  unfold cob2 at2
  exact hom_sub (hom_add (hom_sub (hom_subst (hom_elim h2 h3) hc)
    (hom_subst (hom_elim (hop h1 h2) h3) hc)) (hom_subst (hom_elim h1 (hop h2 h3)) hc))
    (hom_subst (hom_elim h1 h2) hc)
end GlobalTheory.HomogCob
