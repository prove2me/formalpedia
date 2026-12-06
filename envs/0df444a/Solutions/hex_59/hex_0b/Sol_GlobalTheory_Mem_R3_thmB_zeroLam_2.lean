-- Prove2me | solution 2 for GlobalTheory.Mem.R3.thmB_zeroLam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:44:38.766569+00:00
-- url     : https://prove2.me/submissions/b187d079-5158-4743-a590-b911148a8f84

import Mathlib
import Definitions.hex_98.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScalarsZeroPartConventionFixedPlace
import Definitions.hex_49.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PartAtUpdSReFace
import Theorems.hex_6b.hex_76.Thm_GlobalTheory_Mem_R3_lamN_zeroLam
import Theorems.hex_68.hex_ba.Thm_GlobalTheory_Mem_R3_isKap_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.R3
theorem _root_.solution (R : RealDat3 D A3 Ks) (F : Face3 D A3) (c : Fin D.R.m → ℝ) (hZ : ∀ p, R.EEp3 p ≠ ⊥ → ∀ i, R.Wp3 i p ≠ ⊥ ∧ ∀ v, v ≠ A3.A.v0 → R.PartAt F i p v)
    (hB : R.PThmB) : (R.updS R.kap (zeroLam R F c)).PThmB := by
  have h := isKap_congr (lam' := (R.updS R.kap (zeroLam R F c)).lamN) hB
    fun μ j σ hσ => lamN_zeroLam R F c R.kap hZ hσ μ j
  exact (by with_unfolding_all exact (h :))
end GlobalTheory.Mem.R3
