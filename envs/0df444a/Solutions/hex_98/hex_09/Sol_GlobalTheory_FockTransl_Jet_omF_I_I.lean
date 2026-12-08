-- Prove2me | solution 1 for GlobalTheory.FockTransl.Jet.omF_I_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T03:58:42.057617+00:00
-- url     : https://prove2.me/submissions/df832f6d-a93e-4f72-bd16-e29336dd88f2

import Definitions.hex_2a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamF
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefinite
import Definitions.hex_68.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieAlgebrasAtPlaceActFockVectorsByFockOperators
import Definitions.hex_c8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationOperatorMultiplierAntilinear
import Theorems.hex_d2.hex_48.Thm_GlobalTheory_FockTransl_Jet_omF_eq
import Theorems.hex_84.hex_89.Thm_GlobalTheory_FockTransl_Jet_fmR_smul
import Theorems.hex_cc.hex_f9.Thm_GlobalTheory_FockTransl_Jet_omF_I

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
noncomputable section
open GlobalTheory GlobalTheory.FockTransl GlobalTheory.FockTransl.Jet
open Complex
variable {D : D7}
namespace GlobalTheory.FockTransl.Jet
theorem _root_.solution {S T : HSp D} (A : GlobalTheory.ChainFr.Fr S) (B : GlobalTheory.ChainFr.Fr T) (z e : VCx D.what₂.Tau S.rank T.rank) :
    omF A B (I • z) (I • e) = omF A B z e := by
  rw [omF_I, smul_smul, I_mul_I, neg_one_smul, omF_eq, omF_eq]
  have : fmR A B (-e) = -fmR A B e := by
    have h := fmR_smul A B (-1) e
    rw [neg_one_smul, neg_one_smul] at h
    exact h
  rw [this, map_neg, neg_neg]
end GlobalTheory.FockTransl.Jet
