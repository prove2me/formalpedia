-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.ChartLevel.val_lt_of_redM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:22:00.846627+00:00
-- url     : https://prove2.me/submissions/b542945b-6782-4655-93bd-913b59e02070

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_bc.hex_be.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelvsplit
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValLtOfRedM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ChartLevel
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.UG.P Formalism.L2.Forms Matrix
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.Mem.Col2.ChartLevel
theorem _root_.solution {X : Matrix (Fin n) (Fin n) (v.adicCompletion F)} (hX : ∀ a b, X a b ∈ v.adicCompletionIntegers F)
    (h : redM F v X = 1) (a b : Fin n) : Valued.v ((X - 1) a b) < 1 := by
  obtain ⟨X', rfl⟩ := exists_map v hX
  rw [redM_map] at h
  have h1 : (X' - 1).map (IsLocalRing.residue _) = 0 := by
    rw [Matrix.map_sub _ (map_sub _), h, Matrix.map_one _ (map_zero _) (map_one _), sub_self]
  have h2 : IsLocalRing.residue _ ((X' - 1) a b) = 0 := congrFun (congrFun h1 a) b
  rw [IsLocalRing.residue_eq_zero_iff] at h2
  have h3 : X'.map (v.adicCompletionIntegers F).subtype - 1 = (X' - 1).map (v.adicCompletionIntegers F).subtype := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
  rw [h3]
  exact (Valuation.mem_maximalIdeal_iff _ _).1 h2
end GlobalTheory.Mem.Col2.ChartLevel
