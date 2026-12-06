-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.key1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:39:21.19249+00:00
-- url     : https://prove2.me/submissions/2ee985f4-13a8-4f27-8858-2a1a58d68535

import Mathlib
import Definitions.hex_67.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsEtaleFirstChernUntwisted
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_7d.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ConnAbs
import Definitions.hex_b6.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_RedAbs
import Definitions.hex_89.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsFirstChernDeRhamUnique
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_f1.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveCl
import Definitions.hex_c1.hex_11.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SumCoord
import Theorems.hex_b0.hex_cb.Thm_CrystallineSemistableComparison_HT_toV_ex
import Theorems.hex_e2.hex_8d.Thm_CrystallineSemistableComparison_HT_abs1
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_ext
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (P : HTPre l K) {M : Model l K} (hM : M.Sm) {i j d : ℕ} (v : M.V i)
    (g : M.V (i + j)) (y : M.T j) (f : Module.Dual ℚ_[l] (M.V i))
    (hf : ∀ x : M.T i, ∃ w, M.CupT x y w ∧ M.toV (i + j) w = f (M.toV i x) • g) (φ : Module.Dual K (Hdg M.q d (i + j))) :
    qC l (f v) * P.h M d (i + j) g φ =
      ∑ p : (Finset.HasAntidiagonal.antidiagonal d : Finset (ℕ × ℕ)), ∑ s, ∑ s', P.h M p.1.1 i v ((hb P hM i p.1.1).coord s) *
        (P.h M p.1.2 j (M.toV _ y) ((hb P hM j p.1.2).coord s') *
        kC K (φ (cupH M.q (Finset.HasAntidiagonal.mem_antidiagonal.1 p.2) rfl (hb P hM i p.1.1 s) (hb P hM j p.1.2 s')))) := by
  obtain ⟨ζ, hζ, x, hx⟩ := toV_ex M i v
  obtain ⟨w, hw, hw'⟩ := hf x
  have e := P.cup M hM x y w hw (hb P hM i) (hb P hM j) d φ
  rw [hw', ← hx, P.lin, f.map_smul, smul_eq_mul, (qC l).map_mul] at e
  have hq : qC l (ζ : ℚ_[l]) ≠ 0 := (map_ne_zero (qC l)).mpr (fun h => hζ (Subtype.ext h))
  refine abs1 _ _ _ hq _ _ _ (e.trans ?_)
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [P.lin]
end CrystallineSemistableComparison.HT
