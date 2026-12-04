-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PTieH.mem_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:58:47.69915+00:00
-- url     : https://prove2.me/submissions/85bc3a5f-aa74-40d1-8d80-f227970eedf5

import Definitions.hex_66.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelTransport
import Definitions.hex_68.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermMulVecMulVec
import Definitions.hex_3e.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtieLevTransportHerOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PTieH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.PTieB Formalism.FourierDecayAlt.P.PTieL
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
  {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ} {π : Mx P.k P.r → (Wp →L[ℂ] Wp)}
  {π' : Mx P.k P.r → (Wq →L[ℂ] Wq)} {L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r}
  {st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))} {l0 : ℕ} {Bs : B.RealPlaceData P.k P.r Wp Wq}
namespace Formalism.FourierDecayAlt.P.PTieH
theorem _root_.solution {V' : Type} [AddCommGroup V'] [Module ℂ V'] {i : Fin (P.r + 1)}
    (U : RadSp P.k P.r z z' π π' →ₗ[ℂ] V') (K : Submodule ℂ V')
    (h : ∀ Φ, HerGenC S P z z' π π' L st l0 Bs i Φ → U Φ ∈ K) :
    ∀ Φ ∈ herKc S P z z' π π' L st l0 Bs i, U Φ ∈ K := by
  have hle : herKc S P z z' π π' L st l0 Bs i ≤ K.comap U := Submodule.span_le.mpr fun Φ hΦ => h Φ hΦ
  exact fun Φ hΦ => hle hΦ
end Formalism.FourierDecayAlt.P.PTieH
