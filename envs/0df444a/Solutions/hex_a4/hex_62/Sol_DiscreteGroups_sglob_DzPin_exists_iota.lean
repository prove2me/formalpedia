-- Prove2me | solution 1 for DiscreteGroups.sglob.DzPin.exists_iota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:32:20.578475+00:00
-- url     : https://prove2.me/submissions/3e0e802c-4319-450d-ad09-f1749c61d70e

import Mathlib
import Definitions.hex_2c.hex_ef.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinA
import Definitions.hex_ac.hex_2c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickTeich
import Definitions.hex_a6.hex_78.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinB
import Theorems.hex_16.hex_e2.Thm_DiscreteGroups_sglob_Stick_isPrimitiveRoot_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Polynomial
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzPin
namespace DiscreteGroups.sglob.DzPin
theorem _root_.solution (L : Type) [Field L] [NumberField L] (p : ℕ) [hp : Fact p.Prime]
    (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal] (hpQ : (p : 𝓞 L) ∈ Q) {N : ℕ} {μ : 𝓞 L}
    (hμ : IsPrimitiveRoot μ N) (hNQ : (N : 𝓞 L) ∉ Q) (K : Type) [Field K] [Fintype K]
    [Algebra (ZMod p) K] (hK : Fintype.card K = N + 1) : Nonempty (K →+* 𝓞 L ⧸ Q) := by
  letI : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  have hpz : ((p : ℕ) : 𝓞 L ⧸ Q) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
    exact hpQ
  haveI : CharP (𝓞 L ⧸ Q) p := ringChar.of_eq (CharP.ringChar_of_prime_eq_zero hp.out hpz)
  letI : Algebra (ZMod p) (𝓞 L ⧸ Q) := ZMod.algebra _ p
  haveI := FiniteField.isSplittingField_sub K (ZMod p)
  have hμ' : IsPrimitiveRoot (Ideal.Quotient.mk Q μ) N := Stick.isPrimitiveRoot_mk Q hNQ hμ
  have hs : (map (algebraMap (ZMod p) (𝓞 L ⧸ Q)) (X ^ Fintype.card K - X)).Splits := by
    have e : (X ^ Fintype.card K - X : (𝓞 L ⧸ Q)[X]) = X * (X ^ N - C 1) := by
      rw [hK, C_1]; ring
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, e]
    exact Splits.X.mul (X_pow_sub_one_splits hμ')
  exact ⟨(IsSplittingField.lift K (X ^ Fintype.card K - X) hs).toRingHom⟩
end DiscreteGroups.sglob.DzPin
