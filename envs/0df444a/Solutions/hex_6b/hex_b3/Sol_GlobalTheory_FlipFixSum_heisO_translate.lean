-- Prove2me | solution 1 for GlobalTheory.FlipFixSum.heisO_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:44:25.531179+00:00
-- url     : https://prove2.me/submissions/2d2cca03-8aaa-45c3-983c-8b6e0844c0bc

import Mathlib
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
import Definitions.hex_76.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlipIdxNeZero
import Definitions.hex_02.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdemSumMulOfSubset
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_4b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeZeroOfIsVacO
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInertTop
import Definitions.hex_49.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumTranslateSumFixedByFlippedLattice
import Theorems.hex_f2.hex_a9.Thm_GlobalTheory_FlipFixSum_smul_half_zero
import Theorems.hex_e4.hex_df.Thm_GlobalTheory_FlipFixSum_phase_eq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_FinTranslate_heisO_heisO
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_61.hex_3c.Thm_GlobalTheory_HolHom_map_zero_eq_one
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_00.hex_b3.Thm_GlobalTheory_OrientedHeis_heisO_heisO
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_c2.hex_b2.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_heisO_eq
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_PlaceModel_symplO_smul
import Theorems.hex_87.hex_5e.Thm_GlobalTheory_PlaceModel_symplO_zero_right
import Theorems.hex_36.hex_c2.Thm_GlobalTheory_SplitScalar_heisO_heisO
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
import Theorems.hex_a5.hex_30.Thm_GlobalTheory_SplitScalar_symplO_zero_right
import Theorems.hex_7b.hex_f1.Thm_GlobalTheory_UniformLift_map_zero_eq_one
import Theorems.hex_18.hex_bf.Thm_GlobalTheory_WeilVacMove_heisO_heisO
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.FlipFixSum
open GlobalTheory.PlaceModel GlobalTheory.PlaceModelSum GlobalTheory.LevelSeries
variable {D : D7} {S T : HSp D}
set_option maxHeartbeats 1000000
namespace GlobalTheory.FlipFixSum
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)} {f₀ : WO S T → ℂ}
    (hlat : IsLatVac (heisO ψ S T) (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True) f₀)
    {e c b k : AE D} {m : ℕ} (hO : IsOrthSum e) (hc : cA D e = c) (hcc : c * c = c)
    (hec : e * c = 0) (hcb : cA D b = c * (m : AE D) + (1 - c - e)) (hmk : (m : AE D) * k = 1)
    {x y y' : WO S T} (hw : heisO ψ S T (b • x) f₀ = f₀) (hy : c • y = y)
    (hwy : ψ (symplO S T (e • x) ((m : AE D) • y)) = 1) (hxx : ψ (symplOH S T x (c • x)) = 1)
    (hy' : c • y' = y')
    (hl : y + (c * k) • x - y' ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True) :
    heisO ψ S T ((b + c * k) • x) (heisO ψ S T y f₀) = heisO ψ S T y' f₀ := by
  have h1 := GlobalTheory.LatVac.heisO_heisO ψ ((b + c * k) • x) y f₀
  have h2 := GlobalTheory.LatVac.heisO_heisO ψ (y + (c * k) • x) (b • x) f₀
  rw [hw] at h2
  have hsum : (b + c * k) • x + y = y + (c * k) • x + b • x := by rw [add_smul]; abel
  rw [h1, phase_eq hc hcc hec hcb hmk hy hwy hxx, hsum, ← h2]
  have hcq : c • ((c * k) • x) = (c * k) • x := by rw [smul_smul, ← mul_assoc, hcc]
  have hlc : c • (y + (c * k) • x - y') = y + (c * k) • x - y' := by rw [smul_sub, smul_add, hy, hcq, hy']
  have hlc' : cA D e • (y + (c * k) • x - y') = y + (c * k) • x - y' := by rw [hc]; exact hlc
  have hl0 : heisO ψ S T (y + (c * k) • x - y') f₀ = f₀ :=
    hO.conj.heisO_eq (by rw [cA_cA, hc, hec]) hlat _ (AddSubgroup.mem_inf.2 ⟨hl, (mem_half S T).2 hlc'⟩)
  have hcA : cA D c = e := by rw [← hc, cA_cA]
  have hp : symplO S T y' (y + (c * k) • x - y') = 0 := by
    have h' : symplO S T y' (y + (c * k) • x - y') = symplO S T (c • y') (y + (c * k) • x - y') := by rw [hy']
    rw [h', symplO_smul, hcA, smul_half_zero hec hlc, symplO_zero_right]
  have h3 := GlobalTheory.LatVac.heisO_heisO ψ y' (y + (c * k) • x - y') f₀
  rw [hl0, symplOH, hp, mul_zero, AddChar.map_zero_eq_one, one_smul] at h3
  rw [h3, add_sub_cancel]
end GlobalTheory.FlipFixSum
