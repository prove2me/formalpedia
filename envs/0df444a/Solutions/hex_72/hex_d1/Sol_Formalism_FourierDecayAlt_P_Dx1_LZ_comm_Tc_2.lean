-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Dx1.LZ.comm_Tc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T20:47:16.205962+00:00
-- url     : https://prove2.me/submissions/92594f35-f5fd-44ea-bb44-5d020ad914d9

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_19.hex_92.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_good_CV
import Theorems.hex_19.hex_d3.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_good_smul_in
import Theorems.hex_58.hex_67.Thm_Formalism_FourierDecayAlt_P_capelli_commutation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
open Formalism.FourierDecayAlt.Q
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (s Y Y' : ℂ) {f : Mx k r → E} (hf : SmoothLev k r 0 Set.univ f) {g : Mx k r}
    (hg : g ∈ Glev k r 0 ∩ Set.univ) : Tc k r s Y (Tc k r s Y' f) g = Tc k r s Y' (Tc k r s Y f) g := by
  have h1 : CV k r Y (Tc k r s Y' f) g = s • CV k r Y (CV k r Y' f) g :=
    good_smul_in (good_CV Y) ((good_CV Y').sm f hf) s hg
  have h2 : CV k r Y' (Tc k r s Y f) g = s • CV k r Y' (CV k r Y f) g :=
    good_smul_in (good_CV Y') ((good_CV Y).sm f hf) s hg
  have hc := Formalism.FourierDecayAlt.P.capelli_commutation E k r 0 Set.univ f isOpen_univ hf g hg (uC k r 0 Y) (uC k r 0 Y')
  show s • CV k r Y (Tc k r s Y' f) g = s • CV k r Y' (Tc k r s Y f) g
  rw [h1, h2]
  unfold CV
  rw [hc]
end Formalism.FourierDecayAlt.P.Dx1.LZ
