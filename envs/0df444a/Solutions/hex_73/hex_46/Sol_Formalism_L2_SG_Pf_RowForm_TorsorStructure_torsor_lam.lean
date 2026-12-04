-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.TorsorStructure.torsor_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:31:42.956764+00:00
-- url     : https://prove2.me/submissions/acf6149a-f85a-449d-a7cb-cda3f6e20d65

import Mathlib
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
import Definitions.hex_e7.hex_a2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_Torsor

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ)
  (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
  (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
open Formalism.L2.SG.Pf.RowForm.TorsorStructure
variable {X Y u u' κ}
namespace Formalism.L2.SG.Pf.RowForm.TorsorStructure
theorem _root_.solution {R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR} {ρ : ℕ} (s : LiftT X Y u u' κ R ρ) :
    s.1.lam = R.1.1 ∧ s.1.lam' = R.2.1.1 := by
  obtain ⟨-, -, hR, -⟩ := s.2
  have h1 : ((Y.tO u u').rowOf s.1).1.val = R.1.val := congrArg (fun r => r.1.val) hR
  have h2 : ((Y.tO u u').rowOf s.1).2.1.val = R.2.1.val := congrArg (fun r => r.2.1.val) hR
  rw [← h1, ← h2]
  exact ⟨rfl, rfl⟩
end Formalism.L2.SG.Pf.RowForm.TorsorStructure
