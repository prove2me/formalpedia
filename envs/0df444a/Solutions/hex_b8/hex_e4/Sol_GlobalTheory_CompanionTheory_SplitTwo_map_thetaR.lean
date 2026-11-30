-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitTwo.map_thetaR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:06:38.396066+00:00
-- url     : https://prove2.me/submissions/044ddc60-6600-41e5-bb72-a50b48e7fbaa

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_47.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceFiniteAdeleRingCmField
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitTwo
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {n : ℕ}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
variable (q : A ≃+* (B × B) × C) (hq : Continuous q) (hq' : Continuous q.symm)
namespace GlobalTheory.CompanionTheory.SplitTwo
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) (σ : R →+* R) (τ : S →+* S)
    (h : ∀ x, p (σ x) = τ (p x)) (g : GL (Fin n) R) :
    GeneralLinearGroup.map p (thetaR σ n g) = thetaR τ n (GeneralLinearGroup.map p g) := by
  refine Units.ext ?_
  ext i j
  have : (((GeneralLinearGroup.map p g)⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) j i =
      p (((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) j i) := by
    rw [← map_inv]; rfl
  change p (σ _) = τ _
  rw [this, h]
end GlobalTheory.CompanionTheory.SplitTwo
