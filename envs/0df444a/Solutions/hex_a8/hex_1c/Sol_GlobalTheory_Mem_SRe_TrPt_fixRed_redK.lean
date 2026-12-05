-- Prove2me | solution 1 for GlobalTheory.Mem.SRe.TrPt.fixRed_redK
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:08:15.124872+00:00
-- url     : https://prove2.me/submissions/7e8ed75c-557e-4f6f-8d1e-f331084614b2

import Mathlib
import Definitions.hex_81.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodAtOfFixRed
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodAtReductionConjugatedUnitaryElement
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Definitions.hex_1d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateMaximalCompactMemParahoricLevel
import Definitions.hex_e5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteUnitarySelfDualFrameToBaseLatticeFra
import Definitions.hex_1f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubOneIffEntries
import Definitions.hex_f1.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CrdLatEqLatFrame
import Definitions.hex_23.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceCoverProd
import Definitions.hex_0d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRadicalSpanGMul
import Definitions.hex_e0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperLeftBlockEqOneIffOfFullRank
import Theorems.hex_ec.hex_04.Thm_Formalism_L2_SG_Pf_RowDictPf_card_res_host
import Theorems.hex_5c.hex_66.Thm_Formalism_L2_SG_Pf_RowDictPf_wLat_eq
import Theorems.hex_1e.hex_fc.Thm_GlobalTheory_Mem_SRe_TrPt_glue_unif
import Theorems.hex_f6.hex_ac.Thm_GlobalTheory_Mem_SRe_TrPt_redK_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.SRe.TrPt
open Formalism.L2.SG.RowsJoinPinned (castGA)
variable {D : D7} {G' : Type} [Group G'] [Fintype G'] {Pl0 T : Type} {A : FamIn D.what₂.LL G' Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
open Formalism.L2.SG.Pf.RowDictPf
theorem solution (R : RealDat D A Ks) (X : HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D)
    (hιE : ∀ x : X.B.I.E, HEq (X.ιE x) x)
    (eR : G' ≃* G0g D.nd) (plg : (Σ k : Fin 2, D.nd.PlG k) ≃ R.Pg)
    (iso : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), ZMod (D.host.g kv.1) ≃+* kP (plg kv).1)
    (hplw : ∀ kv, ((plg kv : R.Pg) : Pl D.host.E) = D.naut.plGw kv.1 kv.2)
    (hpe : ∀ g kv, R.eG g (plg kv) = Formalism.UG.bc (iso kv : ZMod (D.host.g kv.1) →+* kP (plg kv).1) (eR g kv))
    (t : GA D (D.sp.Y 0))
    (hFr : IsFrame (finE (Yc D 0) t * R.βY 0) (Formalism.L2.Herm.crdLat (Yc D 0) (Yc D 0).L0)) :
    ∃ b : (Σ k : Fin 2, D.nd.PlG k) → Fin D.R.r → Fin X.B.I.n → X.B.I.E, FixRed X (redK R X h eR t) b := by
  have hr := (R.dat0 R.triv).hr
  have hrank : (Yc D 0).rank ≤ D.R.r := by
    have e : X.B.I.n = D.R.r := X.n_eq
    rw [h] at e
    exact e.le
  have hG := fun kv : (Σ k : Fin 2, D.nd.PlG k) =>
    glue_unif X.B.I h X.ιE hιE (wB X (plg kv).1) (plg kv).1 (fun a => Iff.rfl) (D.host.g_prime kv.1)
      (by rw [hplw kv]; exact card_res_host kv.1 kv.2) (iso kv) t (R.βY 0) hFr hr X.n_eq
  choose b hb1 hb2 using hG
  refine ⟨b, fun kv => ⟨?_, fun k hk i => ?_⟩⟩
  · rw [← hplw kv]
    unfold IsRedBasis
    rw [wLat_eq X]
    exact hb1 kv
  · rw [← hplw kv]
    unfold wLf
    rw [wLat_eq X]
    simp only [redK_entry R X h eR plg iso hpe t hrank]
    exact hb2 kv k hk i
