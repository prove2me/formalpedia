-- Prove2me | solution 2 for GlobalTheory.StdFrameModel.not_stdPsi_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:50:27.65448+00:00
-- url     : https://prove2.me/submissions/b32a33e4-6a7c-4b57-8c32-ae7d2f319bcf

import Mathlib
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_76.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReframeVStdOfPosDef
import Definitions.hex_51.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemStdLatticeIffIntegralCoords
import Theorems.hex_e5.hex_39.Thm_GlobalTheory_StdFrameModel_incl_inj
import Theorems.hex_c2.hex_36.Thm_GlobalTheory_StdFrameModel_rank_eq
import Theorems.hex_74.hex_78.Thm_GlobalTheory_StdFrameModel_exists_normOne
import Theorems.hex_1e.hex_4b.Thm_GlobalTheory_StdFrameModel_conj_diag
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.IndefR Formalism.IndefR.principalLevelFrame GlobalTheory.StdFrame
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.StdFrameModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.StdFrame.instCMHostS
variable {D : D7}
namespace GlobalTheory.StdFrameModel
theorem _root_.solution {V : HSp D} {n : ℕ} (hn : 0 < n) {P : RowPsi V n} (h : StdPsi (hostF_eq D) P) :
    ¬ StdPsi (hostF_eq D) (twist P) := by
  intro h'
  have hr := rank_eq h
  obtain ⟨u, hu, hne⟩ := exists_normOne D.host.E
  obtain ⟨⟨β, β', h1, -, h2⟩, -⟩ := h
  obtain ⟨⟨γ, γ', k1, -, k2⟩, -⟩ := h'
  have a := (h2 (conjG D.host.E n (scalG n hu))).symm.trans (k2 (scalG n hu))
  have e1 : ((conjG D.host.E n (scalG n hu)).1.1 : Matrix (Fin n) (Fin n) (ReciprocityTheory.Aut.AL D.host.E)).map (sw D).symm =
      Matrix.diagonal fun _ => (1 : Af D.host.F) ⊗ₜ[D.host.F] (IsCMField.complexConj D.host.E u) := by
    change ((Matrix.diagonal fun _ => (u ⊗ₜ 1 : ReciprocityTheory.Aut.AL D.host.E)).map (ReciprocityTheory.Aut.conjAL D.host.E)).map (sw D).symm = _
    rw [Matrix.diagonal_map (RingHom.map_zero _), Matrix.diagonal_map (RingEquiv.map_zero _)]
    rfl
  have e2 : ((scalG n hu).1.1 : Matrix (Fin n) (Fin n) (ReciprocityTheory.Aut.AL D.host.E)).map (sw D).symm =
      Matrix.diagonal fun _ => (1 : Af D.host.F) ⊗ₜ[D.host.F] u := by
    change (Matrix.diagonal fun _ => (u ⊗ₜ 1 : ReciprocityTheory.Aut.AL D.host.E)).map (sw D).symm = _
    rw [Matrix.diagonal_map (RingEquiv.map_zero _)]
    rfl
  rw [e1, e2, conj_diag _ _ h1, conj_diag _ _ k1] at a
  have b := congrFun (congrFun a ⟨0, hr ▸ hn⟩) ⟨0, hr ▸ hn⟩
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at b
  exact hne (incl_inj D.host.F D.host.E b)
end GlobalTheory.StdFrameModel
