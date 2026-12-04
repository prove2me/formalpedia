-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.toL_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:48:17.177372+00:00
-- url     : https://prove2.me/submissions/d922ca8d-256a-43fe-b775-afd81f76fea4

import Mathlib
import Definitions.hex_86.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeSqrtMulSum
import Definitions.hex_1b.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LdpContDiffOn
import Theorems.hex_8c.hex_f2.Thm_Formalism_L2_DIV_CoF_val_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_15.hex_89.Thm_GlobalTheory_CompanionTheory_KerUniq_val_mem
import Theorems.hex_db.hex_12.Thm_GlobalTheory_CompanionTheory_WaveCp_Rep_isRep_congr
import Theorems.hex_35.hex_c0.Thm_GlobalTheory_CompanionTheory_WaveCp_Rep_isRep_toL
import Theorems.hex_33.hex_a2.Thm_GlobalTheory_CompanionTheory_WaveCp_toL_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep GlobalTheory.CompanionTheory.WaveCp.Rep.Mol
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveCp.Rep.Mol
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [MeasurableSpace (G n)]
    (μ : Measure (G n)) {f h : Mat n → V} (e : Set.EqOn f h (GLs n)) : toL μ f = toL μ h := by
  have : (fun y : G n => f y.val) = fun y => h y.val := funext fun y => e (GlobalTheory.CompanionTheory.KerUniq.val_mem y)
  by_cases hm : MemLp (fun y : G n => f y.val) 2 μ
  · exact (isRep_toL (isRep_congr e (toL_coe hm))).symm
  · have hm' : ¬ MemLp (fun y : G n => h y.val) 2 μ := this ▸ hm
    unfold toL
    rw [dif_neg hm, dif_neg hm']
end GlobalTheory.CompanionTheory.WaveCp.Rep.Mol
