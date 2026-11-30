-- Prove2me | solution 1 for GlobalTheory.CuspRep.pLoc_locGL_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T10:20:13.235849+00:00
-- url     : https://prove2.me/submissions/cd6444fc-f1d0-4b86-ae78-0ff559d78c98

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_92.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwConj
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfValuedEq
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open scoped ContDiff
open GlobalTheory GlobalTheory.CuspRep
variable (E : Type) [Field E] [NumberField E]
variable {E}
namespace GlobalTheory.CuspRep
theorem _root_.solution {a : ℕ} {w v : HeightOneSpectrum (𝓞 E)} (h : v ≠ w) (g : GL (Fin a) (w.adicCompletion E)) :
    GeneralLinearGroup.map (pLoc E v) (locGL E a w g) = 1 := by
  classical
  exact map_cornerGL_of_zero _ _ (fun x =>
    Pi.single_eq_of_ne (M := fun v : HeightOneSpectrum (𝓞 E) => v.adicCompletion E) h x) g
end GlobalTheory.CuspRep
