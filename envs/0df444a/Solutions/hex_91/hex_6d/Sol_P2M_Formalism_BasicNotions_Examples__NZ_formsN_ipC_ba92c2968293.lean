-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_formsN_ipC_ba92c2968293
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:32:30.489562+00:00
-- url     : https://prove2.me/submissions/c3185ddd-4b1f-4aae-bad1-a5d4e028d3c7

import Definitions.hex_01.hex_de.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ClassRecordRowDimensionZero
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
import Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
variable {R : Ranks} {Tau : Type} [Fintype Tau] (hc : Tau → HCParam R) (K : ClsPkg) (T : ℕ) [hT : Fact T.Prime]
  (Dst : ℝ) (hD : 0 < Dst) (du : ℕ) (hdu : 0 < du) (Gam : ℝ) (hG : 1 < Gam)
  (Mt : Type) [AddCommGroup Mt] [Module ℂ Mt] (per : FK (K.cls R.m) →ₗ[ℂ] Mt →ₗ[ℂ] ℂ)
  {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (embLL : LL →+* ℂ)
  (Pl : Rows.Places LL) (hTau : Fintype.card Tau = R.f)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (i : ℕ) (φ ψ : FK (K.cls i)) :
    (formsN hc K T Dst hD du hdu Gam hG Mt per embLL Pl hTau).ipC i φ ψ = ipS (K.cls i) φ ψ := by
  show ∑ c, (((Nat.card (K.stab i c) : ℕ) : ℂ))⁻¹ * (((Nat.card (K.stab i c) : ℕ) : ℂ) *
      (starRingEnd ℂ (φ c ()) * ψ c ())) = _
  rw [ipS_apply]
  exact Finset.sum_congr rfl fun c _ => inv_mul_cancel_left₀ (card_stab_ne K i c) _
end Formalism.BasicNotions.Examples₂.NZ
