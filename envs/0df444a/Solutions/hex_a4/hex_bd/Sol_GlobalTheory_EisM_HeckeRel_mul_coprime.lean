-- Prove2me | solution 1 for GlobalTheory.EisM.HeckeRel.mul_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:32:19.582198+00:00
-- url     : https://prove2.me/submissions/a2adc5cd-b873-4991-a079-18c9d3bf603b

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_a9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedCuspEigenformHeckeRelations
import Theorems.hex_1c.hex_c4.Thm_GlobalTheory_EisM_HeckeRel_ppow_mul
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.HeckeRel
variable {k N : ℕ} {χ : DirichletCharacter ℂ N} {g : ℕ → ℂ}
namespace GlobalTheory.EisM.HeckeRel
theorem _root_.solution (h : Prim k N χ g) : ∀ m n : ℕ, m.Coprime n → g (m * n) = g m * g n := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n hmn
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · rw [Nat.coprime_zero_left] at hmn
      subst hmn; simp [h.one]
    · simp [h.one]
  · have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpm0 : m.minFac ∣ m := Nat.minFac_dvd _
    generalize m.minFac = p at hp hpm0
    obtain ⟨e, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) p hp.ne_one
    have hpm : p ∣ p ^ e * m' := hpm0
    have he : e ≠ 0 := by
      rintro rfl
      simp only [pow_zero, one_mul] at hpm
      exact hm' hpm
    have hm'0 : 0 < m' := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    have hlt : m' < p ^ e * m' := by
      have : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow he p)
      nlinarith
    have hpn : ¬ p ∣ n := fun hd => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpm hd hmn
    have hcop : m'.Coprime n := Nat.Coprime.coprime_dvd_left (dvd_mul_left m' _) hmn
    rw [mul_assoc, ppow_mul h hp (fun hd => (Nat.Prime.dvd_mul hp).1 hd |>.elim hm' hpn),
      ih m' hlt n hcop, ppow_mul h hp hm']
    ring
end GlobalTheory.EisM.HeckeRel
