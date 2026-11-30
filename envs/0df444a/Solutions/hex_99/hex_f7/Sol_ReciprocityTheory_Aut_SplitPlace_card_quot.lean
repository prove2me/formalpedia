-- Prove2me | solution 1 for ReciprocityTheory.Aut.SplitPlace.card_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:27:10.576344+00:00
-- url     : https://prove2.me/submissions/1956d023-33b5-4ec4-aca8-5bf04ad160a5

import Definitions.hex_8f.hex_94.Def_ReciprocityTheory_Automorphisms_Unitary
import Definitions.hex_0a.hex_fb.Def_ReciprocityTheory_Automorphisms_PlaceA
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Theorems.hex_b0.hex_d9.Thm_ReciprocityTheory_Aut_SplitPlace_w_under
import Theorems.hex_b4.hex_49.Thm_ReciprocityTheory_Aut_adic_exists_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.Aut
open NumberField IsDedekindDomain
variable {L : Type*} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L
namespace ReciprocityTheory.Aut
namespace SplitPlace
theorem _root_.solution (s : SplitPlace L) :
    Nat.card (𝓞 L ⧸ s.w.asIdeal) = Nat.card (𝓞 L⁺ ⧸ s.v.asIdeal) := by
  let g := Ideal.quotientMap s.w.asIdeal (algebraMap (𝓞 L⁺) (𝓞 L)) s.w_under.ge
  have hinj : Function.Injective g := Ideal.quotientMap_injective' s.w_under.le
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := adic_exists_approx s.v (s.i (x : L)) (s.split_le_one x)
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
    show _ ∈ s.ideal
    rw [s.split_mem_ideal, ← Valuation.map_neg, RingOfIntegers.coe_eq_algebraMap, map_sub, map_sub,
      neg_sub]
    have e : s.i (algebraMap (𝓞 L) L (algebraMap (𝓞 L⁺) (𝓞 L) a)) =
        algebraMap (𝓞 L⁺) (s.v.adicCompletion L⁺) a := by
      rw [← RingOfIntegers.coe_eq_algebraMap, split_coe_algebraMap, AlgHom.commutes]; rfl
    rw [e]
    exact ha
  exact (Nat.card_eq_of_bijective g ⟨hinj, hsurj⟩).symm
end SplitPlace
end ReciprocityTheory.Aut
