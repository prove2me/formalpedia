-- Prove2me | solution 1 for GlobalTheory.DatumLaw.ent_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:10:04.008638+00:00
-- url     : https://prove2.me/submissions/cb7b45ca-3a1d-48bb-bf4b-43fa70b8cada

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Theorems.hex_1c.hex_8d.Thm_GlobalTheory_DatumLaw_entB_eq_co
import Theorems.hex_07.hex_b7.Thm_GlobalTheory_DatumLaw_co_sub
import Theorems.hex_37.hex_38.Thm_GlobalTheory_DatumLaw_co_bv
import Theorems.hex_28.hex_f3.Thm_GlobalTheory_DatumLaw_co_mid
import Theorems.hex_70.hex_88.Thm_GlobalTheory_SymLevelInv_intAt_ite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable {k₀ n c : ℕ} {ex : ℕ → ℕ}
namespace GlobalTheory.DatumLaw
theorem _root_.solution (hk : k₀ ≤ n) {D : ℕ → Prop} [DecidablePred D] {g : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} {p p' : ℕ}
    (hg : g (bv E (qOf P) k₀ n c ex p') - bv E (qOf P) k₀ n c ex p' ∈ midL P k₀ n c ex D) (hp : p < n + c) (hp' : p' < n + c)
    (hD : D p) : redP P (entB (qOf P) k₀ c n c n ex ex g.toLinearMap p p') = if p = p' then 1 else 0 := by
  obtain ⟨h1, h2⟩ := of_div (co_mid hk hg hp hD)
  have e : entB (qOf P) k₀ c n c n ex ex g.toLinearMap p p' =
      co (qOf P) k₀ n c ex (g (bv E (qOf P) k₀ n c ex p') - bv E (qOf P) k₀ n c ex p') p + if p = p' then 1 else 0 := by
    rw [co_sub, co_bv hk hp hp', sub_add_cancel, entB_eq_co]
    rfl
  rw [e, reduction_add h1 (SymLevelInv.intAt_ite _), h2, zero_add]
  split_ifs
  · exact SymLevelInv.reduction_one' P
  · exact SymLevelInv.redP_zero' P
end GlobalTheory.DatumLaw
