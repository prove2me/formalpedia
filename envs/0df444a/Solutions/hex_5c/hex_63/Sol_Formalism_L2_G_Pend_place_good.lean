-- Prove2me | solution 1 for Formalism.L2.G.Pend.place_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:37:28.038748+00:00
-- url     : https://prove2.me/submissions/6ba19b8d-144a-47ba-bec7-f68f970051e9

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_c2.hex_d8.Thm_P2M_Formalism_L2_G_Pend_dvd_smul__b239d05baf6d
import Theorems.hex_dc.hex_80.Thm_Formalism_L2_G_Pend_block_good
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open MvPolynomial Formalism.GradedWeylDivisibility
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
variable (j m₀ : ℕ) (hm : m₀ + 1 = NN X.G.P.m X.t j)
  (lam : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (m₀ + 1) → ℤ)
  (hlam : ∀ v s (i : Fin (m₀ + 1)), X.nuv v (j + 1) s (i.val + 1) = lam v s i + X.Fl.w v (j + 1) s)
variable (φ : MvPolynomial (Σ v : X.Pl, Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1))) X.G.Kf →ₐ[X.G.Kf] DA X Kc j)
  (hφ : ∀ v s a t, φ (MvPolynomial.X ⟨v, (s, (a, t))⟩) = ySub X Kc j v s (Fin.cast hm a) (Fin.cast hm t))
include hm hlam hφ
namespace Formalism.L2.G.Pend
theorem _root_.solution (v : X.Pl) (P : MvPolynomial (Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1))) X.G.Kf)
    (hP : P ∈ Vsp X.G.Kf (lam v)) :
    (∏ s, denB X Kc j v s) ∣ φ (rename (fun x => (⟨v, x⟩ :
      Σ v : X.Pl, Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1)))) P) * ∏ s, numB X Kc j v s := by
  unfold Vsp tensorLat at hP
  induction hP using Submodule.span_induction with
  | zero => rw [map_zero, map_zero, zero_mul]; exact dvd_zero _
  | add a b _ _ ha hb => rw [map_add, map_add, add_mul]; exact dvd_add ha hb
  | smul c a _ ha => rw [map_smul, map_smul, smul_mul_assoc]; exact dvd_smul' X c ha
  | mem P hP =>
    obtain ⟨F, hF, rfl⟩ := hP
    rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun s _ => ?_
    have hFs : F s ∈ (if Antitone (lamAt (lam v) s) then dualWeyl X.G.Kf (m₀ + 1) (m₀ + 1) (nuOf (lamAt (lam v) s))
      else ⊥) := hF s
    unfold blockEmb
    rw [rename_rename]
    split_ifs at hFs with ha
    · exact block_good X Kc j m₀ hm lam hlam φ hφ v s (F s) hFs
    · rw [(Submodule.mem_bot _).1 hFs, map_zero, map_zero, zero_mul]
      exact dvd_zero _
end Formalism.L2.G.Pend
