-- Prove2me | solution 1 for GlobalTheory.TwistedTransportProof.exists_isLatSum_of_mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:20:16.064063+00:00
-- url     : https://prove2.me/submissions/74a6a06a-c664-4249-b53f-5e056a57e407

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_a8.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransportPrinc
import Definitions.hex_cb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatioConjOfToricRatioConjugates
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomothetyLatSum
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassInvOfUnitTrivial
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValCoordOfMemHatOUnits
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_49.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedTransportOfLatClaims
import Theorems.hex_3b.hex_18.Thm_GlobalTheory_TwistedTransportProof_lattice_princ_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d0.hex_34.Thm_GlobalTheory_CMVal_PicFin_mem_sup
import Theorems.hex_51.hex_37.Thm_GlobalTheory_CMVal_lattice_mul_unit
import Theorems.hex_f4.hex_6c.Thm_GlobalTheory_HomothetyLatSum_homothety
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
open GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols (IsTwistedSum IsSymbol conjChar classOf)
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (IsConjWt IsConjChar upIdele IsLatOf)
open GlobalTheory.ToricTransport (coordIn IsDatum TwistedTransport)
open GlobalTheory GlobalTheory.TwistedTransportProof
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.TwistedTransportProof
theorem _root_.solution [IsCMField E] {I : Type} [Fintype I] {φ : I → E →+* ℂ} (hφ : IsCMType φ) (s : ℕ)
    (κ : I → ℕ) {c : Ideal (OF E)} {y y' : (Af E)ˣ} (h : (QuotientGroup.mk y : PicO c) = QuotientGroup.mk y')
    {S : ℂ → ℂ} (hS : IsLatSum φ (2 * s) κ (lattice c y) S) : ∃ S', IsLatSum φ (2 * s) κ (lattice c y') S' := by
  classical
  rw [QuotientGroup.eq] at h
  obtain ⟨p, ⟨a, rfl⟩, u, hu, hpu⟩ := Subgroup.mem_sup.1 h
  have e1 : y * (Units.map (algebraMap E (Af E)).toMonoidHom a * u) = y' := by rw [hpu, mul_inv_cancel_left]
  have e : y' = Units.map (algebraMap E (Af E)).toMonoidHom a * y * u := by rw [← e1]; ac_rfl
  rw [e, lattice_mul_unit _ hu, lattice_princ_mul]
  exact ⟨_, (GlobalTheory.HomothetyLatSum.homothety E I φ hφ s (lattice c y) κ a S hS).1⟩
end GlobalTheory.TwistedTransportProof
