-- Prove2me | solution 1 for GlobalTheory.DiagLiftFix.idemSum_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:42:49.208688+00:00
-- url     : https://prove2.me/submissions/da6a342b-7691-447b-adb7-2abb9cf0994a

import Mathlib
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DiagonalPaddingLift
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_4d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedHomLatticeIffFrameStabiliserAction
import Definitions.hex_5b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReduction
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
import Definitions.hex_9c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProduct
import Definitions.hex_0d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharTrivialOnIdempotentIntegralUnits
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Theorems.hex_e8.hex_39.Thm_GlobalTheory_DiagLiftFix_resS_mul_eq_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_19.hex_77.Thm_GlobalTheory_IdemRes_resS_idem_eq_one
import Theorems.hex_3e.hex_96.Thm_GlobalTheory_PlaceModelSum_eq_or_mul_eq_zero
import Theorems.hex_14.hex_d3.Thm_GlobalTheory_TameProd_resS_idem_eq_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DiagLiftFix
section Frame
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end Frame
section Mat
open GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPaddingLift GlobalTheory.StepLaw.TypeDatum
variable {κ : Type} [CommRing κ] {r a b : ℕ}
end Mat
section Dat
open GlobalTheory.StepLaw.TypeDatum
variable {D : D7} {a b : ℕ} (L : LevDat D.host.E ℂ a) (hL : L.P = LevelP.triv L.Pg L.r ℂ)
  (χj : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (y : ∀ PP : Pl D.host.E, Matrix (Fin b) (Fin a) (kP PP))
include hL
end Dat
section Dual
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SplitHecke
variable {D : D7} {S T : HSp D}
variable {ψ : AddChar (AF D.host.F) ℂ} {a : AE D} {Λ : AddSubgroup (WO S T)}
end Dual
section Lat
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SplitHecke
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
  {ΛS ΛS' : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT ΛT' : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
end Lat
section Idem
variable {D : D7} {a e : AE D} {P : Finset (Pl D.host.E)} {PP : Pl D.host.E}
private theorem isIdemAt_eq_or_mul_eq_zero {f : AE D} {Q : Pl D.host.E} (hf : Formalism.L2.NTheta.IsIdemAt f Q)
    (he : Formalism.L2.NTheta.IsIdemAt e PP) : (Q = PP → f = e) ∧ (Q ≠ PP → f * e = 0) := by
  rcases GlobalTheory.PlaceModelSum.eq_or_mul_eq_zero hf.1 he.1 with rfl | h
  · refine ⟨fun _ => rfl, fun hne => ?_⟩
    exfalso
    obtain ⟨h1, hr1⟩ := GlobalTheory.IdemRes.resS_idem_eq_one D f Q hf
    have h0 := GlobalTheory.TameProd.resS_idem_eq_zero he (Ne.symm hne) h1
    rw [hr1] at h0
    exact one_ne_zero h0
  · refine ⟨fun hQ => ?_, fun _ => h⟩
    exfalso
    subst hQ
    obtain ⟨h1, hr1⟩ := GlobalTheory.IdemRes.resS_idem_eq_one D f Q hf
    obtain ⟨h2, hr2⟩ := GlobalTheory.IdemRes.resS_idem_eq_one D e Q he
    have h0 := resS_mul_eq_zero h1 h2 h Q hr1
    rw [hr2] at h0
    exact one_ne_zero h0
end Idem
end GlobalTheory.DiagLiftFix
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DiagLiftFix
variable {D : D7} {a e : AE D} {P : Finset (Pl D.host.E)} {PP : Pl D.host.E}
namespace GlobalTheory.DiagLiftFix
theorem _root_.solution (ha : IsIdemSum a P) (hP : PP ∈ P) (he : Formalism.L2.NTheta.IsIdemAt e PP) : a * e = e := by
  obtain ⟨⟨es, hes, hsum⟩, -⟩ := ha
  rw [hsum, Finset.sum_mul, Finset.sum_eq_single PP]
  · rw [(isIdemAt_eq_or_mul_eq_zero (hes PP hP) he).1 rfl]
    exact he.1.1
  · intro Q hQ hne
    exact (isIdemAt_eq_or_mul_eq_zero (hes Q hQ) he).2 hne
  · intro h
    exact absurd hP h
end GlobalTheory.DiagLiftFix
