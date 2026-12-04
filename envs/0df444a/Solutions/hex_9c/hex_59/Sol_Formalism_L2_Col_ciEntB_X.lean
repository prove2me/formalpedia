-- Prove2me | solution 1 for Formalism.L2.Col.ciEntB_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:02:07.220478+00:00
-- url     : https://prove2.me/submissions/228cca48-371a-4515-9b04-9b6ad1174e47

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_71.hex_f0.Thm_Formalism_L2_Col_ciFIdx
import Theorems.hex_07.hex_c7.Thm_Formalism_L2_Col_ciScE_lt
import Theorems.hex_14.hex_52.Thm_Formalism_L2_Col_ciEN
import Theorems.hex_da.hex_f8.Thm_Formalism_L2_Col_ciAtN_inX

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {k₀ n c : ℕ} (hfr : c = 0 ∨ k₀ = n) (ex ex' : ℕ → ℕ) {r : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} {g : Sp E n ≃ₗ[E] Sp E n}
    (hrg : ∀ x, r (Loc.inX E n c x) = Loc.inX E n c (g x)) {p p' : ℕ} (hp : p < n) (hp' : p' < n) :
    LocE.entB q k₀ c n c n ex' ex r.toLinearMap p p' = g (Pi.single ⟨p', hp'⟩ 1) ⟨p, hp⟩ := by
  unfold LocE.entB
  rw [ciFIdx hfr (show p < n + c by omega), ciFIdx hfr (show p' < n + c by omega), ciScE_lt _ hp, ciScE_lt _ hp', sub_self,
    zpow_zero, mul_one, ciEN hp', LinearEquiv.coe_coe, hrg, ciAtN_inX hp]
end Formalism.L2.Col
