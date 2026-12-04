-- Prove2me | solution 1 for Formalism.L2.Col.ocbS_natCast_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:36:44.121235+00:00
-- url     : https://prove2.me/submissions/10ce5a58-85b7-47fb-99df-46f7d5487144

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Theorems.hex_f2.hex_a7.Thm_Formalism_L2_Col_ocbS_charP
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hp : q.Prime) (hcard : Nat.card (𝓞 E ⧸ P.asIdeal) = q)
    (ρ : 𝓞 E ⧸ P.asIdeal) : ∃ ρ₀ : ℕ, ρ₀ < q ∧ ((ρ₀ : ℕ) : 𝓞 E ⧸ P.asIdeal) = ρ := by
  haveI := ocbS_charP hq hp
  haveI : Fact q.Prime := ⟨hp⟩
  haveI : Finite (𝓞 E ⧸ P.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero)
  letI : Fintype (𝓞 E ⧸ P.asIdeal) := Fintype.ofFinite _
  let f := ZMod.castHom (dvd_refl q) (𝓞 E ⧸ P.asIdeal)
  have hinj : Function.Injective f := f.injective
  have hc : Fintype.card (ZMod q) = Fintype.card (𝓞 E ⧸ P.asIdeal) := by
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard]
  obtain ⟨z, hz⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hc⟩).2 ρ
  refine ⟨z.val, ZMod.val_lt z, ?_⟩
  rw [← hz, ZMod.castHom_apply, ZMod.natCast_val]
end Formalism.L2.Col
