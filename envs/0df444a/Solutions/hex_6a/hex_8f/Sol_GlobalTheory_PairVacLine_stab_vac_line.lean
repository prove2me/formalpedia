-- Prove2me | solution 1 for GlobalTheory.PairVacLine.stab_vac_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:29:47.101697+00:00
-- url     : https://prove2.me/submissions/709616b1-6510-4869-b2ff-dc064cb7b268

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_e7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyTwoNotMem
import Definitions.hex_1e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorLatticeStabiliserRightPreservesVacuu
import Definitions.hex_1f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryAdelicSchwartzOfNonzeroLocal
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroComplementaryAdelicSchwartzFunction
import Definitions.hex_79.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergEigenLatticePointAtPlaceLocalIdentity
import Definitions.hex_3c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergEigenProportionalLocalField
import Definitions.hex_89.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumEigenvectorInertCompact
import Theorems.hex_b8.hex_07.Thm_GlobalTheory_PairVacLine_transport_right
import Theorems.hex_7a.hex_d1.Thm_GlobalTheory_PairVacLine_line_of_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_aa.hex_05.Thm_GlobalTheory_InertSph_one_mem_KAt
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_ec.hex_56.Thm_GlobalTheory_ThK_LocalOps_acts_exists
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.PairVacLine
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E)
    (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' → ∀ v, GlobalTheory.PairVac.GoodPlace B M χX v →
      ∀ g ∈ GlobalTheory.InertSph.KAt σ W v, ∃ c : ℂ, Acts (evFin F v) (om (1, g)) (M.vac v) (c • M.vac v) := by
  intro _ F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hP v hG g hg
  obtain ⟨hSB, hne, θ, -, hfix⟩ := hP.good.vac v
  obtain ⟨φ₁, hφ₁SB, hact⟩ := GlobalTheory.ThK.LocalOps.acts_exists hP v (1, g)
    (GlobalTheory.InertSph.one_mem_KAt σ X v).1 hg.1 (M.vac v) hSB
  have hfix₁ := GlobalTheory.PairVacLine.transport_right hP v g hg θ (M.vac v) hSB φ₁ hfix hact
  obtain ⟨c, hc⟩ := GlobalTheory.PairVacLine.line_of_good v hG θ (M.vac v) hSB hne hfix φ₁ hφ₁SB hfix₁
  exact ⟨c, hc ▸ hact⟩
end GlobalTheory.PairVacLine
