-- Prove2me | solution 1 for UpperTheory.GalC.Alg.lenUnit_le_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:35:36.345152+00:00
-- url     : https://prove2.me/submissions/dfb1d538-5f3e-4642-9734-8f1fe1a290ed

import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Definitions.hex_d9.hex_56.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_LengthLeOfSpan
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
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
  [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
namespace UpperTheory.GalC.Alg
theorem _root_.solution {O : Type} [CommRing O] (l : ℕ) {B C E : Type} [AddCommGroup B] [Module O B] [AddCommGroup C] [Module O C]
    [AddCommGroup E] [Module O E] (n : ℕ) (hE : Module.length O E ≠ ⊤) (hB : Module.length O C = ⊤ → Module.length O B = ⊤)
    (h : Module.length O B ≤ Module.length O C + n * Module.length O E) :
    lenUnit (O := O) l B ≤ lenUnit (O := O) l C + n * lenUnit (O := O) l E := by
  unfold lenUnit
  have key : ((Module.length O B).toNat : ℚ) ≤ (Module.length O C).toNat + n * (Module.length O E).toNat := by
    by_cases hC : Module.length O C = ⊤
    · rw [hB hC]
      simp only [ENat.toNat_top, Nat.cast_zero]
      positivity
    · obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hC
      obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp hE
      rw [← hc, ← he] at h
      have h' : Module.length O B ≤ ((c + n * e : ℕ) : ℕ∞) := by
        push_cast
        exact h
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.coe_ne_top _) h')
      rw [← hk] at h'
      rw [← hk, ← hc, ← he]
      simp only [ENat.toNat_coe]
      have := ENat.coe_le_coe.mp h'
      exact_mod_cast this
  rw [mul_div_assoc', ← add_div]
  gcongr
end UpperTheory.GalC.Alg
