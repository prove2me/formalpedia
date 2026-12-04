-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.GLev0.exists_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:16:49.194083+00:00
-- url     : https://prove2.me/submissions/a146f38c-7380-4033-849c-20899e0bc31d

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_66.hex_29.Thm_GlobalTheory_BasePrimes_primes_ok
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
namespace GlobalTheory.Mem.Col2.TC.GLev0
theorem _root_.solution {w : HeightOneSpectrum (𝓞 B.host.E)} (hw : w ∈ (B.primes X).vGs) (c : 𝓞 B.host.E ⧸ w.asIdeal) :
    ∃ n : ℕ, (n : 𝓞 B.host.E ⧸ w.asIdeal) = c := by
  classical
  have hPr := (BasePrimes.primes_ok B X).1
  obtain ⟨i, hi⟩ : ∃ i, w ∈ (B.primes X).vG i := by
    unfold Primes.vGs at hw
    rcases Finset.mem_union.1 hw with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  have hN := hPr.vG_norm i w hi
  have hp := hPr.g_prime i
  haveI : Fact (B.host.g i).Prime := ⟨hp⟩
  haveI := w.isMaximal
  letI : Field (𝓞 B.host.E ⧸ w.asIdeal) := Ideal.Quotient.field _
  haveI : Fintype (𝓞 B.host.E ⧸ w.asIdeal) := Fintype.ofFinite _
  have hc : Fintype.card (𝓞 B.host.E ⧸ w.asIdeal) = B.host.g i := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact hN
  haveI : CharP (𝓞 B.host.E ⧸ w.asIdeal) (B.host.g i) := charP_of_card_eq_prime hc
  obtain ⟨a, rfl⟩ := (ZMod.ringEquiv (𝓞 B.host.E ⧸ w.asIdeal) hc).surjective c
  exact ⟨a.val, by rw [ZMod.natCast_val]; rfl⟩
end GlobalTheory.Mem.Col2.TC.GLev0
