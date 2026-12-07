-- Prove2me | solution 1 for GlobalTheory.GlEmbed.phi_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:18:26.401628+00:00
-- url     : https://prove2.me/submissions/dfaf6fa9-cb09-478b-8f3e-b864bee97c7c

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_66.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis
import Theorems.hex_2e.hex_27.Thm_P2M_GlobalTheory_GlEmbed_cT_smul__61fb7fe7ea83
import Theorems.hex_1d.hex_7a.Thm_GlobalTheory_GlEmbed_secM_one
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GlEmbed
variable {A k : Type} [CommRing A] [Field k] {m : Type} [Fintype m] [DecidableEq m]
variable (c : A →+* A) (e : A) (pr : A →+* k) (sec : k →+ A) (J Ji : Matrix m m A)
variable (he : e * e = e) (hef : e * c e = 0) (pr_sec : ∀ a, pr (sec a) = a) (sec_pr : ∀ x, sec (pr x) = e * x)
include he hef pr_sec sec_pr
namespace GlobalTheory.GlEmbed
theorem _root_.solution (hJ : Ji * J = 1) : phi c e sec J Ji 1 1 = 1 := by
  have hJ' : J * Ji = 1 := mul_eq_one_comm.1 hJ
  unfold phi
  rw [secM_one e pr sec pr_sec sec_pr, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hJ', cT_smul', Formalism.UG.cT_one,
    ← add_smul, ← add_smul]
  have : e + c e + (1 - e - c e) = 1 := by ring
  rw [this, one_smul]
end GlobalTheory.GlEmbed
