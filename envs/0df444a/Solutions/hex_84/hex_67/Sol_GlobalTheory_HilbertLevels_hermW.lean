-- Prove2me | solution 1 for GlobalTheory.HilbertLevels.hermW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:56:20.616421+00:00
-- url     : https://prove2.me/submissions/8eb8a7f6-1e10-441c-b602-e406a01fb4a4

import Mathlib
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_74.hex_0c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeSeed
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OneLeAPlLast
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Theorems.hex_04.hex_b9.Thm_GlobalTheory_HilbertLevels_herm_lev
import Theorems.hex_53.hex_38.Thm_GlobalTheory_HilbertLevels_nP_pos
import Theorems.hex_f4.hex_a0.Thm_GlobalTheory_HilbertLevels_scaled
import Theorems.hex_23.hex_1d.Thm_Formalism_IndefR_Links_hermPos_mono
import Theorems.hex_eb.hex_88.Thm_Formalism_IndefR_Mult_goodPart_le
import Theorems.hex_1c.hex_1a.Thm_Formalism_IndefR_PeterssonHilbertSpace_isHermPos_scale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HilbertLevels
open Formalism.IndefR.Lev Formalism.IndefR.RecTie Formalism.IndefR.PeterssonHilbertSpace
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : TopMultH R)
variable (hinj : ∀ i t, Function.Injective (R.extV i t))
namespace GlobalTheory.HilbertLevels
theorem _root_.solution (hI : Inputs D) (hB : R.BaseW F) (i : Fin D.R.m) :
    IsHermPos ((toLiftReal R F tupT hm hTop hinj).Wc i) ((toLiftReal R F tupT hm hTop hinj).ipWc i) := by
  have h0 := hB.models.νW i
  have hs := scaled (inv_pos.2 (nP_pos F false)) h0.1.1 h0.2
  have e : (toLiftReal R F tupT hm hTop hinj).ipWc i = fun x y =>
      ((∏ ρ, ((dimK _ _ (kapAt (Wc D i) (sg0 D A) ρ) : ℚ) : ℝ) : ℝ) : ℂ) *
        ipMT (R.MW i (sg0 D A)) (ENNReal.ofReal (RealDat.nP F false)⁻¹ • R.νW i) (R.fdW i) x y := by
    funext x y
    unfold LiftReal.ipWc
    push_cast
    rfl
  rw [e]
  exact isHermPos_scale (hermPos_mono (herm_lev hI hB.models.inf (D.sp.W_sig _) (R.MW i (sg0 D A)) (R.βW i)
      (R.datWp i (R.levL F false (sg0 D A))) hs.1 hs.2) (Submodule.map_mono (goodPart_le R.θ (R.MW i (sg0 D A)) _ _ _)))
    (Finset.prod_pos fun ρ _ => by exact_mod_cast hI.dim i (sg0 D A) ρ)
end GlobalTheory.HilbertLevels
