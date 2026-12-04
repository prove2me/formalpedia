-- Prove2me | solution 1 for GlobalTheory.KerT.UK.mem_dnN_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:10:31.751581+00:00
-- url     : https://prove2.me/submissions/4d1f4ee0-0b51-4bfc-b759-a32ca65081df

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UkTermOfMoveStep
import Theorems.hex_a3.hex_cb.Thm_GlobalTheory_KerT_UK_f_smul_eq_zero_iff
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
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (P : ST) (hne : conjPrime₂ P.1 ≠ P.1) (v : Sp E n) :
    v ∈ localization₂ P.1.asIdeal (d.dnN P) ↔ v ∈ d.at P.1 ∧ d.f P v = 0 := by
  rw [(hd.dnN_spec P hne).2.2.2, mem_locP]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨h1, h2⟩ := (hd.mem_kerAt P _).1 h
    have hv : v ∈ d.at P.1 := ⟨s, hs, h1⟩
    exact ⟨hv, (f_smul_eq_zero_iff hd P hs hv).1 h2⟩
  · rintro ⟨hv, h0⟩
    obtain ⟨s, hs, h⟩ := (mem_locP _ _ _).1 hv
    exact ⟨s, hs, (hd.mem_kerAt P _).2 ⟨h, (f_smul_eq_zero_iff hd P hs hv).2 h0⟩⟩
end GlobalTheory.KerT.UK
