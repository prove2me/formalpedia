-- Prove2me | solution 1 for GlobalTheory.Survey.ArchimedeanCompatibility.gam_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:28:03.215486+00:00
-- url     : https://prove2.me/submissions/75fc1459-b08e-4a3a-abc9-1b61a82b0a32

import Mathlib
import Definitions.hex_ed.hex_42.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrincipalCongruenceGamma
import Definitions.hex_b8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoreArithmeticGroupContainsPrincipalCongruence
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsLawsCoreGamAt
import Definitions.hex_4c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedParts
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ArchimedeanGluing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.ArchimedeanCompatibility
open GlobalTheory.IndefiniteRowSideFullHecke.PrincipalCongruenceGamma GlobalTheory.PrincCore
namespace GlobalTheory.Survey.ArchimedeanCompatibility
theorem _root_.solution {D : D7} (T : Core D) : Gam T ↔ GlobalTheory.RunIn.GamAt T := by
  constructor
  · intro h j hj σ hσ k γ h1 h2
    refine h j hj σ hσ k ⟨h1, fun x hx => ?_⟩
    obtain ⟨y, hy, e⟩ := h2 x hx
    exact ⟨y, hy, by rw [e, Nat.cast_smul_eq_nsmul]⟩
  · intro h j hj σ hσ k γ hγ
    refine h j hj σ hσ k γ hγ.1 fun x hx => ?_
    obtain ⟨y, hy, e⟩ := hγ.2 x hx
    exact ⟨y, hy, by rw [e, Nat.cast_smul_eq_nsmul]⟩
end GlobalTheory.Survey.ArchimedeanCompatibility
