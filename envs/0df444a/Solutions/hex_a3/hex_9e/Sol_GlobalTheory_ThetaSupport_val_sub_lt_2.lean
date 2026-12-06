-- Prove2me | solution 2 for GlobalTheory.ThetaSupport.val_sub_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:23:18.953836+00:00
-- url     : https://prove2.me/submissions/a6d8513c-3da3-4184-930b-a657e84800cb

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_6f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceAnnihilatorRelativelyCompact
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
import Definitions.hex_4d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderEqOrSmulUnderEq
import Definitions.hex_11.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsKilledHeisenbergAverageIsotropic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
open GlobalTheory GlobalTheory.ThetaSupport
open GlobalTheory.IdemModTwo GlobalTheory.SplitHecke
variable {D : D7}
variable {v : HeightOneSpectrum (𝓞 D.host.F)} {e : AE D}
variable {π : AE D →+* Fv D.host.F v} {PP : Pl D.host.E}
namespace GlobalTheory.ThetaSupport
theorem _root_.solution (φ : Datum.EAf D →+* Fv D.host.F v)
    (hres : ∀ s : Formalism.L2.Herm.intAf D.host.F D.host.E, resS D.host.F PP s = 0 → Valued.v (φ s) < 1) {a b : ℕ} (hr : a ≤ b)
    {U : Matrix (Fin b) (Fin a) (Datum.EAf D)} (hU : IsIntM U) (hU' : topL a (redM PP U) = 1) (j i : Fin a) :
    Valued.v (U.map φ (Fin.castLE hr j) i - if j = i then 1 else 0) < 1 := by
  have h1 := congrFun (congrFun hU' j) i
  rw [topL, dif_pos ⟨(Fin.castLE hr j).2, i.2⟩, redM, dif_pos (hU _ _), Matrix.one_apply] at h1
  by_cases h : j = i
  · rw [if_pos h] at h1 ⊢
    have h2 := hres (⟨_, hU (Fin.castLE hr j) i⟩ - 1) (by
      rw [RingHom.map_sub, sub_eq_zero, RingHom.map_one]
      exact h1)
    rwa [AddSubgroupClass.coe_sub, RingHom.map_sub, Subring.coe_one, RingHom.map_one] at h2
  · rw [if_neg h] at h1 ⊢
    rw [sub_zero]
    exact hres ⟨_, hU (Fin.castLE hr j) i⟩ h1
end GlobalTheory.ThetaSupport
