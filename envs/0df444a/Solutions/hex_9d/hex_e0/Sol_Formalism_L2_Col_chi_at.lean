-- Prove2me | solution 1 for Formalism.L2.Col.chi_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:51:30.227155+00:00
-- url     : https://prove2.me/submissions/8e16c2c3-318c-426b-b20c-a72fede4be89

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Theorems.hex_73.hex_79.Thm_Formalism_L2_Col_exists_theta
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ 1 ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution (w : HeightOneSpectrum (𝓞 (gaussFields ι LL hE).E)) {p : ℕ} (hp : p.Prime)
    (hw : Ideal.absNorm w.asIdeal = p) (h2 : Nat.Coprime 2 p) (h24 : (2 : ZMod p) ^ 2 ≠ 2 ^ 4)
    (om : ∀ q : ℕ, (ZMod q)ˣ →* (CoF ι LL)ˣ) (hom : Function.Injective (om p)) :
    ∃ χ : Fin 2 → ((𝓞 (gaussFields ι LL hE).E ⧸ w.asIdeal)ˣ →* (CoF ι LL)ˣ), Function.Injective χ ∧
      ∀ q : ℕ, Ideal.absNorm w.asIdeal = q → ∀ (j : Fin 2) (a : (ZMod q)ˣ)
        (x : (𝓞 (gaussFields ι LL hE).E ⧸ w.asIdeal)ˣ),
        (x : 𝓞 (gaussFields ι LL hE).E ⧸ w.asIdeal) =
          (((a : ZMod q).val : ℕ) : 𝓞 (gaussFields ι LL hE).E ⧸ w.asIdeal) →
        χ j x = om q a ^ (2 * (j.1 + 1)) := by
  have hfin : Finite (𝓞 (gaussFields ι LL hE).E ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  have hcard : Nat.card (𝓞 (gaussFields ι LL hE).E ⧸ w.asIdeal) = p := by
    rw [← hw, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  obtain ⟨θ, hθs, hθ⟩ := exists_theta hp hcard
  have key : ∀ n n' : ℕ, ((om p).comp θ) ^ n = ((om p).comp θ) ^ n' → (2 : ZMod p) ^ n = 2 ^ n' := by
    intro n n' h
    obtain ⟨x, hx⟩ := hθs (ZMod.unitOfCoprime 2 h2)
    have h1 := DFunLike.congr_fun h x
    rw [MonoidHom.pow_apply, MonoidHom.pow_apply, MonoidHom.comp_apply, hx, ← map_pow, ← map_pow] at h1
    have h3 := congrArg Units.val (hom h1)
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] at h3
    exact_mod_cast h3
  refine ⟨fun j => ((om p).comp θ) ^ (2 * (j.1 + 1)), ?_, ?_⟩
  · intro j j' h
    fin_cases j <;> fin_cases j'
    · rfl
    · exact (h24 (key 2 4 h)).elim
    · exact (h24 (key 4 2 h).symm).elim
    · rfl
  · intro q hq j a x hx
    obtain rfl : p = q := hw.symm.trans hq
    rw [MonoidHom.pow_apply, MonoidHom.comp_apply, hθ a x hx]
end Formalism.L2.Col
