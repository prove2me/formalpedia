-- Prove2me | solution 1 for GlobalTheory.AinfXi.isUnit_of_coeff_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T11:56:38.985018+00:00
-- url     : https://prove2.me/submissions/49270eea-d347-475c-bee0-22c0b53c4af5

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_22.hex_e8.Def_ReciprocityTheory_DualLattices_CyclicRecursionStatement
import Definitions.hex_8c.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_XiMulNu
import Definitions.hex_a1.hex_09.Def_ReciprocityTheory_DualLattices_AinfFacts
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Theorems.hex_56.hex_c7.Thm_GlobalTheory_AinfXi_coeff_pow_pow_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal
open GlobalTheory GlobalTheory.AinfXi
variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
namespace GlobalTheory.AinfXi
theorem _root_.solution {x : PreTilt O p} (h : IsUnit (PreTilt.coeff 0 x)) : IsUnit x := by
  have hn : ∀ n, IsUnit (PreTilt.coeff n x) := fun n =>
    (isUnit_pow_iff (pow_ne_zero n hp.out.ne_zero)).1 (by rw [coeff_pow_pow_zero]; exact h)
  have hu : ∀ n, (hn (n + 1)).unit ^ p = (hn n).unit := fun n =>
    Units.ext (by simp [PreTilt.coeff_pow_p])
  let f : ℕ → ModP O p := fun n => (((hn n).unit⁻¹ : (ModP O p)ˣ) : ModP O p)
  have hf : ∀ n, f (n + 1) ^ p = f n := fun n => by
    simp only [f]
    rw [← Units.val_pow_eq_pow_val, inv_pow, hu]
  let y : PreTilt O p := (⟨f, hf⟩ : Perfection (ModP O p) p)
  refine isUnit_iff_exists_inv.2 ⟨y, ?_⟩
  refine Perfection.ext fun n => ?_
  change PreTilt.coeff n (x * y) = PreTilt.coeff n 1
  rw [map_mul, map_one]
  change PreTilt.coeff n x * f n = 1
  exact IsUnit.mul_val_inv (hn n)
end GlobalTheory.AinfXi
