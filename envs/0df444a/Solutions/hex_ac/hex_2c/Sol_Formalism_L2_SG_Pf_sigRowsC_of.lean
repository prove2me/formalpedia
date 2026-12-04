-- Prove2me | solution 1 for Formalism.L2.SG.Pf.sigRowsC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:12:43.207149+00:00
-- url     : https://prove2.me/submissions/3a4a7e77-1124-403d-9763-f9d2f775c334

import Mathlib
import Definitions.hex_f9.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataForm
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.MassDataForm Formalism.L2.SG.Pf.RowForm MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (Y : Formalism.L2.SG.Full.Full X)
    (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
    (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ) (sd C Th : ℝ)
    (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ) (Q : Formalism.L2.SG.PairVal.PairSys D u u' (X.Fu u) (Y.what₂ u))
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
    (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
    (hRR : RowRegroupC X Y u u' κ) (hCF : ClassFrameC X hb Y u u' X0 ψ sd C Th vR Q M δ i0 i0' νq κ)
    (hTor : TorsorC X Y u u' vR i0 i0' νq κ) (hCA : ClassAbsC X Y u u' vR i0 i0' νq κ)
    (hc : 0 < (bCF X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th vR Q M δ i0 i0' νq).c0 *
      (bCF X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th vR Q M δ i0 i0' νq).c0') :
    SigRowsC X hb Y u u' X0 ψ sd C Th vR Q M δ i0 i0' νq κ := by
  unfold SigRowsC
  unfold ClassFrameC at hCF
  generalize hcdef : (bCF X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th vR Q M δ i0 i0' νq).c0 *
    (bCF X hb Y.hK (Y.FN u) (Y.FN u') u u' X0 ψ (Y.tO u u') sd C Th vR Q M δ i0 i0' νq).c0' = c at hCF hc ⊢
  have hG : ∀ q : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR × ℕ,
      ‖liftVal X Y u u' vR i0 i0' νq κ q.1 q.2‖ ^ 2 =
        c * ‖∑' s : LiftT X Y u u' κ q.1 q.2, liftVec X Y u u' s.1‖ ^ 2 := by
    intro q
    rw [hCF q.1 q.2, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hGs : Summable (fun q : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR × ℕ =>
      ‖liftVal X Y u u' vR i0 i0' νq κ q.1 q.2‖ ^ 2) :=
    (hRR.2.1.mul_left c).congr fun q => (hG q).symm
  have hGs' : Summable (fun p : ℕ × Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR =>
      ‖liftVal X Y u u' vR i0 i0' νq κ p.2 p.1‖ ^ 2) :=
    (Equiv.prodComm _ _).summable_iff.mpr hGs
  have hcls : ∀ ρ, ‖clsVec X Y u u' vR i0 i0' νq κ ρ‖ ^ 2 =
      ∑' R, ‖liftVal X Y u u' vR i0 i0' νq κ R ρ‖ ^ 2 := fun ρ => (hTor ρ).2.symm
  refine ⟨hCA, (hGs'.prod).congr fun ρ => (hcls ρ).symm, ?_⟩
  have h1 : c * SigOf (Y.tO u u') =
      ∑' q : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR × ℕ, ‖liftVal X Y u u' vR i0 i0' νq κ q.1 q.2‖ ^ 2 := by
    rw [hRR.2.2, ← tsum_mul_left]
    exact tsum_congr fun q => (hG q).symm
  have h2 : (∑' q : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR × ℕ,
      ‖liftVal X Y u u' vR i0 i0' νq κ q.1 q.2‖ ^ 2) =
      ∑' p : ℕ × Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR, ‖liftVal X Y u u' vR i0 i0' νq κ p.2 p.1‖ ^ 2 :=
    (Equiv.prodComm _ _).tsum_eq (fun p : ℕ × Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR =>
      ‖liftVal X Y u u' vR i0 i0' νq κ p.2 p.1‖ ^ 2)
  rw [h1, h2, hGs'.tsum_prod' fun ρ => (hTor ρ).1]
  exact tsum_congr fun ρ => (hcls ρ).symm
end Formalism.L2.SG.Pf
