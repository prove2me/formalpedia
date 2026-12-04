-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SatGramActR.toTerm_tmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:59:39.590156+00:00
-- url     : https://prove2.me/submissions/4467ba69-f7a1-4121-aafa-e3f13d061a59

import Mathlib
import Definitions.hex_5b.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActRRep
import Definitions.hex_cf.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FormHermitianPositive
import Definitions.hex_c8.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeviColsPf
import Definitions.hex_5e.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActR
import Theorems.hex_20.hex_77.Thm_Formalism_L2_SG_Pf_SatGramActR_tmap_cls
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c3.hex_f5.Thm_Formalism_L2_SG_Pf_toTermRel_holds
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.NormCut Formalism.L2.SG.Pf.SatGramRep
  Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramActR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (x : X.B.I.GA) (β : (VS D).V ≃ₗ[D.host.E] (VS D).V)
namespace Formalism.L2.SG.Pf.SatGramActR
theorem _root_.solution (hN : AutFConjN) (hx : RatLink X x β) (t : GTerm X u u' F0 F0' what₂ rows') :
    (tmap x β hN hx t).toTerm = t.toTerm := by
  by_cases hβ : β ∈ Formalism.L2.SG.Saturated.AutF t.lam' (lf D F0')
  · have hTR := Formalism.L2.SG.Pf.toTermRel_holds X u u' F0 F0'
    have mk_congr : ∀ (A B : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
        (hA : TermDef.PD D t.lam (lf D F0) u' A) (hB : TermDef.PD D t.lam (lf D F0) u' B), A = B →
        TermDef.mk t.lam (lf D F0) (TermDef.PD D t.lam (lf D F0) u') ⟨A, hA⟩ =
          TermDef.mk t.lam (lf D F0) (TermDef.PD D t.lam (lf D F0) u') ⟨B, hB⟩ := by
      rintro A B hA hB rfl
      rfl
    let f : GCar X u u' F0 F0' t.lam t.lam' → TermDef.TermQ t.lam (lf D F0) (TermDef.PD D t.lam (lf D F0) u') :=
      fun p => TermDef.mk _ _ _ ⟨mapLF p.1.2 (lf D F0'), p.2.2.2.2⟩
    have hf : ∀ p q, GRel X u u' F0 F0' t.lam t.lam' p q → f p = f q := by
      intro p q h
      exact Quot.sound (hTR _ _ p q h)
    have key : ∀ c : GQ X u u' F0 F0' t.lam t.lam', f (Quot.out c) = Quot.lift f hf c :=
      fun c => congrArg (Quot.lift f hf) (Quot.out_eq c)
    have h1 := tmap_cls x β hN hx t hβ
    have h2 : f (tmap x β hN hx t).rep = f (rmul x β hx hβ t.rep) :=
      (key (tmap x β hN hx t).cls).trans (by rw [h1])
    have h3 : f (rmul x β hx hβ t.rep) = f t.rep :=
      mk_congr _ _ _ _ (mapLF_mul_aut hβ t.rep.1.2 t.rep.2.2.1)
    show (⟨t.lam, t.mem, f (tmap x β hN hx t).rep⟩ : TermDef.Term D u u' F0 what₂) = ⟨t.lam, t.mem, f t.rep⟩
    rw [h2, h3]
  · have h : tmap x β hN hx t = t := by
      show (⟨t.lam, t.mem, t.lam', t.mem', cmap x β hN hx t.cls⟩ : GTerm X u u' F0 F0' what₂ rows') = t
      rw [cmap_neg x β hN hx hβ]
    rw [h]
end Formalism.L2.SG.Pf.SatGramActR
