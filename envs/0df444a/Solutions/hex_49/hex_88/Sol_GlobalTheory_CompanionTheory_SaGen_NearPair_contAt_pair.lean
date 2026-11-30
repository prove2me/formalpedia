-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.NearPair.contAt_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:43:56.465443+00:00
-- url     : https://prove2.me/submissions/6513da51-7e13-48ad-aacc-8e91754606b2

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_a0.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryQuadraticPairPerturbNearby
import Theorems.hex_75.hex_19.Thm_GlobalTheory_CompanionTheory_SaGen_NearPair_continuous_qr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NearPair
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {M : ℕ}
namespace GlobalTheory.CompanionTheory.SaGen.NearPair
theorem _root_.solution (c : R →+* R) (hc : Continuous c) (Jm : Matrix (Fin M) (Fin M) R) {P : Type} [TopologicalSpace P]
    (p₀ : P) (f g : P → Fin M → R) (s t : P → R) (hf : ContinuousAt f p₀) (hg : ContinuousAt g p₀)
    (hs : ContinuousAt s p₀) (ht : ContinuousAt t p₀) :
    ContinuousAt (fun p => qr c Jm (f p) (s p) * qr c Jm (g p) (t p)) p₀ := by
  have hq := continuous_qr c hc Jm
  have h : Continuous fun q : ((Fin M → R) × R) × ((Fin M → R) × R) => qr c Jm q.1.1 q.1.2 * qr c Jm q.2.1 q.2.2 :=
    (hq.comp continuous_fst).matrix_mul (hq.comp continuous_snd)
  exact ContinuousAt.comp (f := fun p => ((f p, s p), (g p, t p)))
    (g := fun q : ((Fin M → R) × R) × ((Fin M → R) × R) => qr c Jm q.1.1 q.1.2 * qr c Jm q.2.1 q.2.2)
    h.continuousAt ((hf.prodMk hs).prodMk (hg.prodMk ht))
end GlobalTheory.CompanionTheory.SaGen.NearPair
