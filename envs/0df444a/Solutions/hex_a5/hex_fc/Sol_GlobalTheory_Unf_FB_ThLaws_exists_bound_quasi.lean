-- Prove2me | solution 1 for GlobalTheory.Unf.FB.ThLaws.exists_bound_quasi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:21:11.690531+00:00
-- url     : https://prove2.me/submissions/82ed4d93-fcc2-4252-b2f7-33a02ab3fd1a

import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_4d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittExtensionHomMulEmbeddedAnisotropic
import Definitions.hex_bb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnisotropicTermsMeanZeroUnipotentRadical
import Definitions.hex_d6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselThetaCharIntegrandLaws
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_db.hex_f0.Thm_GlobalTheory_TowerRestrict_lattice_Mx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf GlobalTheory.Unf.FB
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FB GlobalTheory.Unf.FB.ThLaws
variable {D : D7}
namespace GlobalTheory.Unf.FB.ThLaws
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) {S L : HSp D}
    {y : WO S L → ℂ} (hy : Quasi ψ S L y) : ∃ M : ℝ, ∀ w, ‖y w‖ ≤ M := by
  obtain ⟨-, -, -, -, -, K, hK, hKc⟩ := GlobalTheory.MixModel.lattice_Mx D L.rank S.rank
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hy.2.continuousOn
  refine ⟨C, fun w => ?_⟩
  obtain ⟨γ, ⟨γ0, rfl⟩, hγ⟩ := hKc w
  have h2 : ‖y w‖ = ‖y (ratW L S γ0 + w)‖ := by rw [hy.1 γ0 w, norm_mul, hψ.2.1, one_mul]
  rw [h2]
  exact hC _ hγ
end GlobalTheory.Unf.FB.ThLaws
