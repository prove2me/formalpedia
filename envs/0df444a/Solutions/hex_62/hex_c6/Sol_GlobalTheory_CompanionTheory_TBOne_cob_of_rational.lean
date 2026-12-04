-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TBOne.cob_of_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:23:47.696838+00:00
-- url     : https://prove2.me/submissions/6e3e3b0c-e4f6-4cf7-b4b6-cde8e4d2ceb4

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Definitions.hex_31.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalKsOfGood
import Definitions.hex_68.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamSubrepQuotientAndStrictness
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_d5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesLatticeTrivialQuotient
import Theorems.hex_c5.hex_b7.Thm_GlobalTheory_CompanionTheory_TBOne_cob_core
import Theorems.hex_7a.hex_2f.Thm_GlobalTheory_CompanionTheory_TBOne_mem_range_of_filV
import Theorems.hex_43.hex_15.Thm_GlobalTheory_CompanionTheory_TBOne_map_eq_actVdR
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_d2.hex_04.Thm_GlobalTheory_InvariantLift_denom
import Theorems.hex_05.hex_19.Thm_GlobalTheory_InvariantLift_finOL
import Theorems.hex_fc.hex_60.Thm_GlobalTheory_InvariantLift_lat_bases
import Theorems.hex_94.hex_d0.Thm_GlobalTheory_InvariantLift_lat_smul
import Theorems.hex_07.hex_d2.Thm_GlobalTheory_InvariantLift_modTopLL
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TBOne
open TensorProduct Module GlobalTheory.InvariantLift
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
set_option maxHeartbeats 4000000
namespace GlobalTheory.CompanionTheory.TBOne
theorem _root_.solution (AI : LocAinf l P) (K LL : FinExt l)
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (f : ↥(GK K) → ↥T.L.T)
    (e j : ℕ) (hle : Gj K j ≤ GK K)
    (one : ↥(Mxi (AinfSub l) (xiU AI) 0))
    (β : ↥(Mxi (AinfSub l) (xiU AI) 0) →+ P.R.BdR)
    (b1 : ∀ (c : ℤ_[l]) m, β (c • m) = algebraMap ℤ_[l] ℚ_[l] c • β m)
    (b3 : ∀ m, β m ∈ (P.PD K).Fil ((e : ℤ) + 1) ↔
      (m : WCb l) ∈ Mxi (AinfSub l) (xiU AI) ((e : ℤ) + 1))
    (b4 : ∀ x ∈ (P.PD K).Fil 0, ∃ (k : ℕ) (m : ↥(Mxi (AinfSub l) (xiU AI) 0)),
        algebraMap ℤ_[l] ℚ_[l] (l : ℤ_[l]) ^ k • x - β m ∈ (P.PD K).Fil ((e : ℤ) + 1))
    (b5 : ∀ (g : GQ l) (m m' : ↥(Mxi (AinfSub l) (xiU AI) 0)), (m' : WCb l) = AI.actWCbHom g m →
        β m' = P.actQdR g (β m))
    (hβ1 : β one = 1)
    (w : T.V ⊗[ℚ_[l]] P.R.BdR) (hwF : w ∈ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) 0)
    (hcob : ∀ g : ↥(GK K), actVdR (P.PD K) T.ρ g w - w = (f g : T.V) ⊗ₜ[ℚ_[l]] (1 : P.R.BdR)) :
    letI := zlMod LL T
    ∃ k : ℕ, IsCob (repQ AI (Gj K j) ((actTZ LL T).comp (Subgroup.inclusion hle)) 0 ((e : ℤ) + 1))
      (fun g => (l : ℤ_[l]) ^ k • (f (Subgroup.inclusion hle g) ⊗ₜ[ℤ_[l]]
        (Submodule.Quotient.mk one : Qab (AinfSub l) (xiU AI) 0 ((e : ℤ) + 1)))) := by
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  haveI := modTopLL LL
  haveI := finOL LL
  letI := zlMod LL T
  obtain ⟨n, bT, bV, hb⟩ := lat_bases (R := ℤ_[l]) (F := ℚ_[l]) (LL := ↥LL.1) (O := ↥(OL LL))
    (fun _ => rfl) (denom LL) T
  have hX : XiOK (AinfSub l) (AI.actWCbHom.comp (Gj K j).subtype) (xiU AI) :=
    ⟨fun g x hx => (xiOK AI).1 (g : GQ l) x hx, (xiOK AI).2.1, fun g => (xiOK AI).2.2 (g : GQ l)⟩
  obtain ⟨k, x, hx⟩ := cob_core bT bV T.L.T.subtype.toAddMonoidHom
    (lat_smul (R := ℤ_[l]) (F := ℚ_[l]) (LL := ↥LL.1) (O := ↥(OL LL)) (fun _ => rfl) T) β b1 hb
    (l : ℤ_[l]) (((P.PD K).Fil 0).restrictScalars ℚ_[l])
    (((P.PD K).Fil ((e : ℤ) + 1)).restrictScalars ℚ_[l])
    ((Mxi (AinfSub l) (xiU AI) ((e : ℤ) + 1)).comap (Mxi (AinfSub l) (xiU AI) 0).subtype)
    b3 b4 (G := ↥(Gj K j))
    (fun g => (actTZ LL T).comp (Subgroup.inclusion hle) g) (fun g => actM hX 0 g)
    (fun g => (T.ρ (Subgroup.inclusion hle g)).restrictScalars ℚ_[l])
    (fun g => ((P.PD K).actdR (Subgroup.inclusion hle g)).toLinearMap.restrictScalars ℚ_[l])
    (fun _ _ => rfl)
    (fun g m => (b5 (g : GQ l) m _ rfl).trans (P.PD_actdR K (Subgroup.inclusion hle g) _).symm)
    (fun g x hx => (P.PD K).Fil_G (Subgroup.inclusion hle g) _ x hx)
    (fun g => actQab hX 0 ((e : ℤ) + 1) g) (fun _ _ => rfl)
    w (mem_range_of_filV (P.PD K) 0 w hwF) (fun g => f (Subgroup.inclusion hle g)) one
    (fun g => by
      rw [map_eq_actVdR (P.PD K) T.ρ, hcob, hβ1]
      rfl)
  exact ⟨k, x, fun g => hx g⟩
end GlobalTheory.CompanionTheory.TBOne
