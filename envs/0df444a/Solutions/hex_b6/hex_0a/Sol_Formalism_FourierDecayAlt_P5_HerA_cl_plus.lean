-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerA.cl_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:23:58.660156+00:00
-- url     : https://prove2.me/submissions/8213d0a4-9d51-4f84-a80f-f53e67fcc136

import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Theorems.hex_ec.hex_8e.Thm_Formalism_FourierDecayAlt_P5_HerA_entries_mem_mul
import Theorems.hex_a2.hex_4b.Thm_Formalism_FourierDecayAlt_P5_HerA_entries_mem_of_four
import Theorems.hex_fb.hex_0a.Thm_Formalism_FourierDecayAlt_P5_HerA_ins_mem
import Theorems.hex_83.hex_d2.Thm_Formalism_FourierDecayAlt_P5_HerA_reflection_entries_mem
import Theorems.hex_1e.hex_2d.Thm_Formalism_FourierDecayAlt_P5_HerA_zfn_mem
import Theorems.hex_92.hex_8d.Thm_Formalism_FourierDecayAlt_P5_HerA_l_mem
import Theorems.hex_cd.hex_55.Thm_Formalism_FourierDecayAlt_P5_HerA_scal_mem
import Theorems.hex_54.hex_94.Thm_Formalism_FourierDecayAlt_P5_ins_mem
import Theorems.hex_e0.hex_6c.Thm_Formalism_FourierDecayAlt_P_W_entries_mem_mul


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
    (hz : ∀ g ∈ zfns L, g ∈ 𝒜) (a : S) {Ya : ℂ} (hY : star Ya = Ya) (hYs : Ya ∈ st.inv) (hY1s : Ya + 1 ∈ st.inv)
    (h0 : Ya ∈ f.inv) (h1 : Ya + 1 ∈ f.inv) : Cl 𝒜 st (f.plus L a Ya) := by
  have hl := l_mem L st f hf hC hz hY hYs h0 h1
  obtain ⟨hz1, hz2, hz3, hz4, hz5, hz6⟩ := zfn_mem (S := S) (𝒜 := 𝒜) L hz
  have h0m : (0 : SlopeTestRemainingChoices S A) ∈ entSub 𝒜 := (entSub 𝒜).zero_mem
  have h1m : (1 : SlopeTestRemainingChoices S A) ∈ entSub 𝒜 := (entSub 𝒜).one_mem
  have hY1 : star (Ya + 1) = Ya + 1 := by simp [hY]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (entSub 𝒜).mul_mem (ins_mem a (entries_mem_mul (entries_mem_of_four hz2 h0m h0m hz4)
      (entries_mem_of_four h1m h0m ((entSub 𝒜).mul_mem hz5 hl) hz5))) hC.1
  · exact (entSub 𝒜).mul_mem hC.2.1 (ins_mem a (entries_mem_mul (entries_mem_of_four h1m h0m (neg_mem hl) hz6)
      (entries_mem_of_four hz1 h0m h0m hz3)))
  · exact (entSub 𝒜).mul_mem hC.2.2.1 (ins_mem a (entries_mem_of_four
      ((entSub 𝒜).smul_mem (hC.2.2.2.2.2.2 (Ya + 1) hY1s hY1) _) h0m h0m (hC.2.2.2.2.2.1 Ya hY)))
  · exact (entSub 𝒜).mul_mem hC.2.2.2.1 (ins_mem a (entries_mem_of_four
      ((entSub 𝒜).smul_mem (hC.2.2.2.2.2.1 (Ya + 1) hY1) _) h0m h0m (hC.2.2.2.2.2.2 Ya hYs hY)))
  · intro Y hYr
    exact entries_mem_mul (hC.2.2.2.2.1 Y hYr) (reflection_entries_mem a (Y - Ya))
  · intro Y hYr
    exact (entSub 𝒜).mul_mem (hC.2.2.2.2.2.1 Y hYr) (ins_mem a (entries_mem_of_four (scal_mem _) h0m h0m h1m))
  · intro Y hYs' hYr
    exact (entSub 𝒜).mul_mem (hC.2.2.2.2.2.2 Y hYs' hYr) (ins_mem a (entries_mem_of_four (scal_mem _) h0m h0m h1m))
end Formalism.FourierDecayAlt.P5.HerA
