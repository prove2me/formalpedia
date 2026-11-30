-- Prove2me | solution 1 for GlobalTheory.JumpDictionaryFoundation.chi_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:59:47.34643+00:00
-- url     : https://prove2.me/submissions/8498e0b1-1ca0-4cd3-b487-364e2f3054f8

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PrimeTypeRows
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_00.hex_87.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistedGLEmbedding
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DeterminantInTorus
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fd.hex_e8.Thm_ReciprocityTheory_Gal_cycZ_of_isFrob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
open GlobalTheory GlobalTheory.JumpDictionaryFoundation
variable (D : D7)
variable (i : D.nd.Loc)
namespace GlobalTheory.JumpDictionaryFoundation
theorem _root_.solution (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ D.R.t) (w : PlE D.host) (hw : SplitOut D.nd i w)
    (B : ValuationSubring D.nd.Om) (σ : GE D.nd) (hB : IsPlaceOver (F := D.host.E) B w)
    (hσ : IsFrob (F := D.host.E) B (normV w) σ) :
    D.naut.frobEig (D.naut.lpTw (D.naut.locG (D.naut.tw (D.naut.muC i) D.naut.etaTinv) w) (blockExp D k)) =
      {D.naut.iotaQC i (iotaOQ D.nd D.naut i ((D.nd.chi i k σ : (D.nd.O i)ˣ) : D.nd.O i))} := by
  obtain ⟨hu, hf⟩ := D.naut.chi_mu i w hw
  rw [blockExp, ← D.naut.lpTw_add, D.naut.frobEig_tw _ _ ((D.naut.unr_tw _ _).2 hu), hf B σ hB hσ,
    Multiset.map_singleton, D.nd.chi_def i k h1 h2]
  congr 1
  have hc := cycZ_of_isFrob (l := D.nd.l i) hw.2.1 hB hσ
  let F : (D.nd.O i)ˣ →* ℂˣ := Units.map (iotaO D.nd D.naut i).toMonoidHom
  have hF : ∀ u : (D.nd.O i)ˣ, D.naut.iotaQC i (iotaOQ D.nd D.naut i (u : D.nd.O i)) = (F u : ℂ) := fun _ => rfl
  have he : (F (((Units.map (algebraMap ℤ_[D.nd.l i] (D.nd.O i)).toMonoidHom).comp
      (cycZ (F := D.host.E) (Ω := D.nd.Om) (D.nd.l i))) σ) : ℂ) = (normV w : ℂ) := by
    change iotaO D.nd D.naut i (algebraMap ℤ_[D.nd.l i] (D.nd.O i)
      ((cycZ D.host.E D.nd.Om (D.nd.l i) σ : ℤ_[D.nd.l i]ˣ) : ℤ_[D.nd.l i])) = _
    rw [hc, map_natCast, map_natCast]
  rw [hF, MonoidHom.mul_apply, MonoidHom.zpow_apply, map_mul, map_zpow, Units.val_mul,
    Units.val_zpow_eq_zpow_val, he, ← Complex.cpow_intCast]
  push_cast
  rfl
end GlobalTheory.JumpDictionaryFoundation
