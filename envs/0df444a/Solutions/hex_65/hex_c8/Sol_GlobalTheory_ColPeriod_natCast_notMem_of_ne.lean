-- Prove2me | solution 1 for GlobalTheory.ColPeriod.natCast_notMem_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:03:06.61214+00:00
-- url     : https://prove2.me/submissions/2b7c752b-0ec4-4682-9f4b-744226496780

import Mathlib
import Definitions.hex_7e.hex_71.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BadPrimesPeriodBound
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedWeylLatticeHermitianDuality
import Definitions.hex_38.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPDelStdOfIsBasisAt
import Definitions.hex_20.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotDvdCardOfInjective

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
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV Polynomial
open scoped Matrix
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
namespace GlobalTheory.ColPeriod
theorem _root_.solution {E : Type} [Field E] [NumberField E] {a p : ℕ} (ha : a.Prime) (hp : p.Prime) (h : a ≠ p)
    (w : HeightOneSpectrum (𝓞 E)) (hw : ((p : ℕ) : 𝓞 E) ∈ w.asIdeal) : ((a : ℕ) : 𝓞 E) ∉ w.asIdeal :=
  GlobalTheory.GO.natCast_notMem_of_coprime ((Nat.coprime_primes ha hp).2 h) w hw
end GlobalTheory.ColPeriod
