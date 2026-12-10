-- Prove2me | solution 1 for GlobalTheory.ValSchur.tr_inv_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T09:48:23.440671+00:00
-- url     : https://prove2.me/submissions/b0eb6d5b-10c6-4a91-be07-a5768f00662f

import Mathlib
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_8a.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictValCPf
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_80.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RieszEigenvectorSesquilinearFunctionSpace
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_59.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitOfUnitary
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.Forms Matrix MeasureTheory MvPolynomial
open Formalism.REAL (fockF)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ValSchur
variable {ι : Type} [Fintype ι] {n : ℕ}
variable {G : ι → Matrix (Fin n) (Fin n) ℂ}
omit [Fintype ι]
namespace GlobalTheory.ValSchur
theorem _root_.solution {g : ι → Matrix (Fin n) (Fin n) ℂ} (hg : ∀ τ, IsUnit (g τ).det) (hg' : ∀ τ, IsUnit ((g τ)⁻¹).det)
    (z : Frames G) : Frames.tr (fun τ => (g τ)⁻¹) hg' (Frames.tr g hg z) = z :=
  Subtype.ext (funext fun τ => by
    show (g τ)⁻¹ * (g τ * z.1 τ) = z.1 τ
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hg τ), Matrix.one_mul])
end GlobalTheory.ValSchur
