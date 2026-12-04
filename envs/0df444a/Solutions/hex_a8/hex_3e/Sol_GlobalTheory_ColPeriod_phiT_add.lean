-- Prove2me | solution 1 for GlobalTheory.ColPeriod.phiT_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:46:30.044148+00:00
-- url     : https://prove2.me/submissions/a7cf3730-50a1-489c-928a-11fe65a9ac08

import Mathlib
import Definitions.hex_76.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeFactsAt
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainWideTwistTransport
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator (FnModAt FnMod facTop facPen Zmu)
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)
open GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation (StdOver IsFrames)
open GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable (jetSum RatIdx)
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (WtCompat InDeg HAt LatWithBasis)
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {a b : ℕ} {P : HeightOneSpectrum (𝓞 E)}
  {N : Submodule (𝓞 E) (Sp E a)} {N' : Submodule (𝓞 E) (Sp E b)} {f : Sp E a ≃ₗ[E] Sp E a} {f' : Sp E b ≃ₗ[E] Sp E b}
namespace GlobalTheory.ColPeriod
theorem _root_.solution {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))} (d : Deco E a ST SG) {d' : Deco E b ST SG'} (hd' : d'.Ok)
    {T : ℕ} (hT : ∀ Q : ST, (T : 𝓞 E) ∈ Q.1.asIdeal) (x : HomE E a b) {z : HomE E a b}
    (hz : ∀ Q : ST, ∃ z' ∈ homAt {Q.1} d.N d'.N, z = (T : E) • z') : phiT K d d' (x + z) = phiT K d d' x := by
  have key : ∀ (x z : HomE E a b), (∀ Q : ST, ∃ z' ∈ homAt {Q.1} d.N d'.N, z = (T : E) • z') →
      (∀ Q : ST, ∀ y ∈ d.at Q.1, x y ∈ d'.at Q.1 ∧ d'.f Q (x y) = d.f Q y) →
      ∀ Q : ST, ∀ y ∈ d.at Q.1, (x + z) y ∈ d'.at Q.1 ∧ d'.f Q ((x + z) y) = d.f Q y := by
    intro x z hz h Q y hy
    obtain ⟨z', hz', rfl⟩ := hz Q
    have h1 : z' y ∈ d'.at Q.1 := hz' Q.1 (Finset.mem_singleton_self _) y hy
    have e : (x + (T : E) • z') y = x y + (T : 𝓞 E) • z' y := by
      rw [LinearMap.add_apply, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    rw [e]
    refine ⟨add_mem (h Q y hy).1 (Submodule.smul_mem _ _ h1), ?_⟩
    rw [hd'.f_add Q _ (h Q y hy).1 _ (Submodule.smul_mem _ _ h1), hd'.f_smul Q _ _ h1,
      Ideal.Quotient.eq_zero_iff_mem.2 (hT Q), zero_mul, add_zero, (h Q y hy).2]
  classical
  unfold phiT
  refine if_congr ⟨fun h => ?_, key x z hz⟩ rfl rfl
  have := key (x + z) (-z) (fun Q => by
    obtain ⟨z', hz', rfl⟩ := hz Q
    exact ⟨-z', neg_mem hz', (smul_neg _ _).symm⟩) h
  rwa [add_neg_cancel_right] at this
end GlobalTheory.ColPeriod
