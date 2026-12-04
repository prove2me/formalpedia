-- Prove2me | solution 1 for GlobalTheory.PerfdLat.CycElem.theta_xiN_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:04:10.652959+00:00
-- url     : https://prove2.me/submissions/0a7fe281-7d61-4aa9-94ed-4f014a20c93a

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Theorems.hex_19.hex_8e.Thm_GlobalTheory_PerfdLat_CycElem_theta_phiInv_iterate_pow
import Theorems.hex_be.hex_85.Thm_GlobalTheory_PerfdLat_CycElem_theta_xiN_mul
import Theorems.hex_5c.hex_5e.Thm_GlobalTheory_PerfdLat_CycElem_associated_theta_xiN_pow
import Theorems.hex_39.hex_27.Thm_GlobalTheory_PerfdLat_CycElem_exists_ringHom
import Theorems.hex_a4.hex_0a.Thm_GlobalTheory_PerfdLat_isSMulRegular_zeta_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.CycElem
variable {p : ℕ} [Fact p.Prime] (S : CycPerfd p)
namespace GlobalTheory.PerfdLat.CycElem
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (S : CycPerfd p) (n : ℕ),
    (∀ a : Ainf p S.R, fontaineTheta S.R p ((phiInv p S.R)^[n] a) ^ p ^ n - fontaineTheta S.R p a ∈
      Ideal.span {(p : S.R)}) ∧
    (∃ u : (S.R)ˣ, fontaineTheta S.R p (xiN S (n + 1)) ^ p ^ (n + 1) = u * (p : S.R)) ∧
    IsSMulRegular S.R (fontaineTheta S.R p (xiN S (n + 1))) ∧
    ∃ s : S.R →+* S.R ⧸ Ideal.span {fontaineTheta S.R p (xiN S (n + 1))}, ∀ a : Ainf p S.R,
      s (fontaineTheta S.R p a) = Ideal.Quotient.mk _ (fontaineTheta S.R p ((phiInv p S.R)^[n + 1] a)) := by
  intro p _ S n
  refine ⟨theta_phiInv_iterate_pow S n, ?_, ?_, exists_ringHom S (n + 1)⟩
  · obtain ⟨u, hu⟩ := (associated_theta_xiN_pow S n).symm
    exact ⟨u, by rw [← hu, mul_comm]⟩
  · exact IsSMulRegular.of_mul (a := zeta S.ε (n + 2) - 1)
      (by rw [mul_comm, theta_xiN_mul]; exact isSMulRegular_zeta_sub_one S n)
end GlobalTheory.PerfdLat.CycElem
