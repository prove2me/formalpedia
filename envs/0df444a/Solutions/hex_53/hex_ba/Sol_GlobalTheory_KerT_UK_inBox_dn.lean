-- Prove2me | solution 1 for GlobalTheory.KerT.UK.inBox_dn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:20:41.775608+00:00
-- url     : https://prove2.me/submissions/c4eea15a-6f7a-41bb-9f9c-219ffbf5e3bf

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UkTermOfMoveStep
import Theorems.hex_47.hex_ba.Thm_GlobalTheory_KerT_UK_mem_dnN_at
import Theorems.hex_c1.hex_07.Thm_GlobalTheory_KerT_UK_hom_smul
import Theorems.hex_29.hex_a2.Thm_GlobalTheory_KerT_UK_dnN_at_ne
import Theorems.hex_a8.hex_a5.Thm_GlobalTheory_KerT_UK_inBox_of
import Theorems.hex_84.hex_dc.Thm_GlobalTheory_CharValCompare_dt_eq
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_71.hex_f1.Thm_GlobalTheory_CharValCompare_exists_isFr
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CharValCompare_intAt_iff
import Theorems.hex_aa.hex_eb.Thm_GlobalTheory_CharValCompare_ordDet_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.UK
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree (AgreeOff InBox moveScal idxExp locScal)
open GlobalTheory.CharValCompare (IsFr exists_isFr ordDet_eq intAt_iff dt dt_eq dt_ne)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n a b : ℕ} {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.KerT.UK
theorem _root_.solution {K : Type} [Field K] {SA SB : Finset (HeightOneSpectrum (𝓞 E))} (hS : ∀ Q, Q ∈ SA ↔ Q ∈ ST ∨ Q ∈ SB) {cA cB : ℕ}
    (hc : ∀ Q : ST, (cB : 𝓞 E) ∈ Q.1.asIdeal) {d : Deco E a ST SG} {d' : Deco E b ST SG'} (hd : d.Ok) (hd' : d'.Ok) {P : ST}
    (hP : MoveHyp ST SG P) (hP' : MoveHyp ST SG' P) {Ξ₀ : HomE E a b → K} (h₀ : InBox SB cA cB (d.dnN P) (d'.dnN P) Ξ₀) :
    InBox SA cA cB (d.dnN P) (d'.dnN P) fun x => phiT K d d' x * Ξ₀ x := by
  refine inBox_of hS hd' h₀ (fun x hr Q v hv => ?_) fun z Q hz v hv => ?_
  · by_cases hQ : Q = P
    · subst hQ
      obtain ⟨m1, m2⟩ := (mem_dnN_at hd Q hP.ne v).1 hv
      exact (mem_dnN_at hd' Q hP'.ne _).2 ⟨(hr Q v m1).1, (hr Q v m1).2.trans m2⟩
    · rw [dnN_at_ne hd hP hQ] at hv
      rw [dnN_at_ne hd' hP' hQ]
      exact (hr Q v hv).1
  · by_cases hQ : Q = P
    · subst hQ
      rw [← hom_smul, ← mem_dnN_at hd' Q hP'.ne]
      refine hz _ ((mem_dnN_at hd Q hP.ne _).2 ⟨Submodule.smul_mem _ _ hv, ?_⟩)
      rw [hd.f_smul Q _ _ hv, Ideal.Quotient.eq_zero_iff_mem.2 (hc Q), zero_mul]
    · rw [dnN_at_ne hd hP hQ, dnN_at_ne hd' hP' hQ] at hz
      exact ⟨Submodule.smul_mem _ _ (hz v hv), by
        rw [hd'.f_smul Q _ _ (hz v hv), Ideal.Quotient.eq_zero_iff_mem.2 (hc Q), zero_mul]⟩
end GlobalTheory.KerT.UK
