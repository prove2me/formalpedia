-- Prove2me | solution 4 for GlobalTheory.SymBridge.TopAgree.zPos_ixSucc_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:46:48.8383+00:00
-- url     : https://prove2.me/submissions/38e1e11f-98df-49be-8690-614e4038c4b9

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_82.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ZPosIxSuccInl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.SymBridge GlobalTheory.SymBridge.TopAgree
variable {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable {k : Type} [Field k]
theorem solution {κ l τ j : ℕ} (u : Fin τ) :
    zPos (ixSucc (Fin κ ⊕ Fin l) (Fin τ) j (Sum.inr u)) = κ + l + j * τ + u := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold zPos; try unfold ixSucc; try unfold Sum.inr; first | rfl | omega | ring | norm_num | simp_all | grind)
