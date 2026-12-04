-- Prove2me | solution 1 for GlobalTheory.FunObj.CosetTT.wd_mem_TT_of_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:58:13.899921+00:00
-- url     : https://prove2.me/submissions/9232521a-4974-413f-b642-0c49cb120b1e

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_0e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaFunctionsAllLevelsClosure
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_cf.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitBlockCosetThetaVectorMemThetaFunctions
import Theorems.hex_a8.hex_e4.Thm_GlobalTheory_FunObj_CosetTT_sd_stdL
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f0.hex_c5.Thm_GlobalTheory_InertSign_Wd_Wd
import Theorems.hex_54.hex_50.Thm_GlobalTheory_ThetaLevels_bc_nsmul_left
import Theorems.hex_4a.hex_f2.Thm_GlobalTheory_ThetaLevels_bc_nsmul_right
import Theorems.hex_0a.hex_af.Thm_GlobalTheory_ThetaLevels_wd_entire
import Theorems.hex_17.hex_21.Thm_GlobalTheory_ThetaTriple_nice_of_klat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open scoped nonZeroDivisors
open GlobalTheory.InertSign
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.CosetTT
variable {D : D7}
namespace GlobalTheory.FunObj.CosetTT
theorem _root_.solution {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (hc : Crv D cc δ) {a d : ℕ} {x : VC D a d}
    {M : ℕ} (hM : 0 < M) (hx : M • x ∈ La0 D (tor0 D cc δ) a d) {F : VC D a d → ℂ}
    (hF : F ∈ TT D (tor0 D cc δ) a d) : Wd D (tor0 D cc δ) x F ∈ TT D (tor0 D cc δ) a d := by
  have k : KLat D (tor0 D cc δ) (La0 D (tor0 D cc δ) a d) := Or.inr ⟨_, _, sd_stdL a, sd_stdL d, rfl⟩
  have n0 := GlobalTheory.ThetaTriple.nice_of_klat hc k
  obtain ⟨hd, m, hm, hF⟩ := hF
  refine ⟨GlobalTheory.ThetaLevels.wd_entire D _ _ hd, m * M, Nat.mul_pos hm hM, fun y hy => ?_⟩
  have hmy := AddSubgroup.nsmul_mem _ hy m
  have h1 : bc D (tor0 D cc δ) ((m * M) • y) x = 1 := by
    rw [mul_comm, mul_smul, GlobalTheory.ThetaLevels.bc_nsmul_left, ← GlobalTheory.ThetaLevels.bc_nsmul_right]
    exact n0.2.1 _ hmy _ hx
  have h2 : bc D (tor0 D cc δ) x ((m * M) • y) = 1 := by
    rw [mul_comm, mul_smul, GlobalTheory.ThetaLevels.bc_nsmul_right, ← GlobalTheory.ThetaLevels.bc_nsmul_left]
    exact n0.2.1 _ hx _ hmy
  have h3 : Wd D (tor0 D cc δ) ((m * M) • y) F = F := by
    rw [mul_smul]; exact hF _ (AddSubgroup.nsmul_mem _ hy M)
  have h4 := Wd_Wd D (tor0 D cc δ) x ((m * M) • y) F
  rw [h3, h2, add_comm] at h4
  rw [Wd_Wd, h1, h4]
end GlobalTheory.FunObj.CosetTT
