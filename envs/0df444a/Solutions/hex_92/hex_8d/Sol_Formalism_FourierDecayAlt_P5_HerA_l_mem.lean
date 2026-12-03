-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerA.l_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:50:49.468447+00:00
-- url     : https://prove2.me/submissions/0067c067-15e3-469f-9d52-2e82ff889827

import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Theorems.hex_3e.hex_40.Thm_Formalism_FourierDecayAlt_P5_HerA_l_eq
import Theorems.hex_1e.hex_2d.Thm_Formalism_FourierDecayAlt_P5_HerA_zfn_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Fr
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
variable {𝒜 : StarSubalgebra ℂ A}
namespace Formalism.FourierDecayAlt.P5.HerA
theorem _root_.solution (L : LevelData A r) (st : Start A) (f : FrameData S A) (hf : IsFrame L f) (hC : Cl 𝒜 st f)
    (hz : ∀ g ∈ zfns L, g ∈ 𝒜) {Y : ℂ} (hY : star Y = Y) (hYs : Y ∈ st.inv) (h0 : Y ∈ f.inv)
    (h1 : Y + 1 ∈ f.inv) : f.l L Y ∈ entSub 𝒜 := by
  rw [l_eq L f hf h0 h1]
  have hT := hC.2.2.2.2.1 Y hY 1 0
  have hG := (zfn_mem (S := S) (𝒜 := 𝒜) L hz).2.2.2.2.2
  exact (entSub 𝒜).mul_mem ((entSub 𝒜).mul_mem (hC.2.2.2.2.2.2 Y hYs hY) hG)
    ((entSub 𝒜).mul_mem ((entSub 𝒜).mul_mem hC.1 hT) hC.2.1)
end Formalism.FourierDecayAlt.P5.HerA
