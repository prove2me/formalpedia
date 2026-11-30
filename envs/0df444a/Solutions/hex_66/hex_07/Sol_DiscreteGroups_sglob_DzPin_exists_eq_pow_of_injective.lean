-- Prove2me | solution 1 for DiscreteGroups.sglob.DzPin.exists_eq_pow_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:16:46.763118+00:00
-- url     : https://prove2.me/submissions/778fa876-fb98-4bdf-ab0e-cb0c03aab080

import Mathlib
import Definitions.hex_f9.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValMain
import Definitions.hex_2c.hex_ef.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzPin
namespace DiscreteGroups.sglob.DzPin
theorem _root_.solution {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    (Ω θ : G →* ℂˣ) (hΩ : Function.Injective Ω) : ∃ k : ℕ, θ = Ω ^ k := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf γ = Fintype.card G :=
    (orderOf_eq_card_of_forall_mem_zpowers hγ).trans Nat.card_eq_fintype_card
  have : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  have h1 : IsPrimitiveRoot γ (Fintype.card G) := hord ▸ IsPrimitiveRoot.orderOf γ
  have hprim : IsPrimitiveRoot ((Ω γ : ℂˣ) : ℂ) (Fintype.card G) :=
    (h1.map_of_injective hΩ).map_of_injective (f := Units.coeHom ℂ) Units.val_injective
  have hθ : ((θ γ : ℂˣ) : ℂ) ^ Fintype.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  obtain ⟨k, -, hk⟩ := hprim.eq_pow_of_pow_eq_one hθ
  refine ⟨k, MonoidHom.ext fun z => Units.ext ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, γ ^ j = z := by
    have hz := hγ z
    rw [← mem_powers_iff_mem_zpowers] at hz
    exact hz
  rw [MonoidHom.pow_apply, map_pow, map_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, ← hk, ← pow_mul, ← pow_mul, mul_comm]
end DiscreteGroups.sglob.DzPin
