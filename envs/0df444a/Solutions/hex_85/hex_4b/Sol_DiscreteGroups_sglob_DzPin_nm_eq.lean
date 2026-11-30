-- Prove2me | solution 1 for DiscreteGroups.sglob.DzPin.nm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:27:45.621553+00:00
-- url     : https://prove2.me/submissions/bd85f434-fd44-4781-9008-0ef3638240ef

import Mathlib
import Definitions.hex_2c.hex_ef.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinA
import Definitions.hex_ac.hex_2c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickTeich
import Definitions.hex_a6.hex_78.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinB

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
theorem _root_.solution {g : ℕ} [hg : Fact g.Prime] {n : ℕ} {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod g) K] (hK : Fintype.card K = g ^ n) (Ω : Kˣ →* ℂˣ) (m : ℕ) :
    ((Ω.comp (Units.map (algebraMap (ZMod g) K).toMonoidHom)) ^ m).comp
        (Units.map (Algebra.norm (ZMod g) : K →* ZMod g)) = Ω ^ ((g ^ n - 1) / (g - 1) * m) := by
  have hg2 := hg.out.two_le
  have hfin : Module.finrank (ZMod g) K = n := by
    have h := Module.card_eq_pow_finrank (K := ZMod g) (V := K)
    rw [ZMod.card, hK] at h
    exact (Nat.pow_right_injective hg2 h).symm
  refine MonoidHom.ext fun z => ?_
  have hz : Units.map (algebraMap (ZMod g) K).toMonoidHom
      (Units.map (Algebra.norm (ZMod g) : K →* ZMod g) z) = z ^ ((g ^ n - 1) / (g - 1)) := by
    refine Units.ext ?_
    simp only [Units.coe_map, Units.val_pow_eq_pow_val, MonoidHom.coe_coe,
      RingHom.toMonoidHom_eq_coe]
    rw [FiniteField.algebraMap_norm_eq_prod_pow, Finset.prod_pow_eq_pow_sum, Nat.card_zmod, hfin,
      Nat.geomSum_eq hg2]
  rw [MonoidHom.comp_apply, MonoidHom.pow_apply, MonoidHom.comp_apply, hz, map_pow, ← pow_mul,
    MonoidHom.pow_apply]
end DiscreteGroups.sglob.DzPin
