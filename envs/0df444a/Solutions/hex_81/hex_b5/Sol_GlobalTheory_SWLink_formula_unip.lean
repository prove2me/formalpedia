-- Prove2me | solution 1 for GlobalTheory.SWLink.formula_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:58:18.704696+00:00
-- url     : https://prove2.me/submissions/083a2511-8385-4479-952c-8b9df1e7a81c

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_86.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCoordinatesInInfiniteFamily
import Definitions.hex_f6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviChartBlockDiagonalAdjointStatement
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPtAnti
import Theorems.hex_f7.hex_c2.Thm_GlobalTheory_SWLink_IsTrans_right
import Theorems.hex_9a.hex_66.Thm_GlobalTheory_SWLink_invOf_two_mul
import Theorems.hex_27.hex_e3.Thm_GlobalTheory_SWLink_zmul
import Theorems.hex_5f.hex_c6.Thm_GlobalTheory_SWLink_mulz
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_29.hex_3c.Thm_GlobalTheory_AutFunCompare_adj_adj
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_AutFunCompare_adj_mul
import Theorems.hex_3b.hex_31.Thm_GlobalTheory_BadShare_Basic_adj_adj
import Theorems.hex_bb.hex_d6.Thm_GlobalTheory_CartanTrace_adj_mul
import Theorems.hex_11.hex_9a.Thm_GlobalTheory_FockCompare_IsCart_adj_mul
import Theorems.hex_8e.hex_30.Thm_GlobalTheory_Ker_ONBasis_adj_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_69.hex_97.Thm_GlobalTheory_RatEqui_adj_mul
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_RatRow_adj_adj
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_f4.hex_15.Thm_GlobalTheory_SWLink_IsChartW_pt_mul
import Theorems.hex_fd.hex_f6.Thm_GlobalTheory_SWLink_symp_pt
import Theorems.hex_71.hex_15.Thm_GlobalTheory_SchwartzCoord_mem_schwartzA_comp_coord
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_4d.hex_e1.Thm_GlobalTheory_SplitOnto_adj_adj
import Theorems.hex_d6.hex_5c.Thm_GlobalTheory_SplitOnto_adj_mul
import Theorems.hex_8e.hex_c8.Thm_GlobalTheory_UnitarySplit_adj_adj
import Theorems.hex_29.hex_e6.Thm_GlobalTheory_UnitarySplit_adj_mul
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_mul



set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SWLink
variable {D : D7} {n : ℕ} {V : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {χ : (AE D)ˣ →* Circle} {θ : InfFam D}
  {μ : Measure (Mx D V.rank n)} {ω : StdUnn.G D n →* Module.End ℂ (schwartzA θ V.rank n)}
  {J : Matrix (Fin n) (Fin n) D.host.E} {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E}
  {T : GL (Fin (n + n)) D.host.E} {κ : UD D J₂ ≃* StdUnn.G D n} {ι : UD D (-V.gram) ≃ₜ* GA D V} {d : ℕ}
  {ε : Module.Basis (Fin d) D.host.F D.host.E} {co : Dbx V J₂ d}
  {om : UD D (-V.gram) × UD D J₂ →* Module.End ℂ ((Fin V.rank × Fin n × Fin d → AF D.host.F) → ℂ)}
namespace GlobalTheory.SWLink
theorem _root_.solution (hθ : IsInfFam θ) (hω : StdUnn.IsWeilSch ψ χ θ V μ ω)
    (hG : T.1ᵀ * J₂ * T.1.map D.sp.cm.sig = StdUnn.Jst D n) (hκ : IsChartW T κ) (hco : IsCoord V T ε co)
    (hom : IsTrans ε ι κ ω om) {b : UD D J₂} {β : Mx D n n} (hβ : StdUnn.mat (κ b) = StdUnn.blk4 1 β 0 1)
    {φ : (Fin V.rank × Fin n × Fin d → AF D.host.F) → ℂ}
    (hφ : φ ∈ schA D.host.F (Fin V.rank × Fin n × Fin d)) (x : Mx D V.rank n) :
    om (1, b) φ (co.e (pt T 0 x)).1 =
      ψ (⅟(2 : AF D.host.F) * symp (R := AF D.host.F) (cAl D) (-1) (incM D.host.F (-V.gram)) (incM D.host.F J₂)
        (pt T 0 x ⬝ (umat b)ᵀ) (pt T 0 x)) * φ (co.e (pt T 0 x)).1 := by
  have hS := GlobalTheory.SchwartzCoord.mem_schwartzA_comp_coord D θ hθ V.rank n d ε ⟨φ, hφ⟩
  have e1 : StdUnn.inner V (x ⬝ adj β : Mx D V.rank n) x = β ⬝ StdUnn.inner V x x := by
    rw [StdUnn.inner, StdUnn.inner, adj_mul, adj_adj, Matrix.mul_assoc]
  have e2 : ∀ y, StdUnn.inner V y (0 : Mx D V.rank n) = 0 := fun y => by rw [StdUnn.inner, mulz, mulz]
  rw [hκ.pt_mul hβ, (hco _ _).1, hom.right _ hφ ⟨_, hS⟩ rfl, hω.unip _ _ hβ, symp_pt V hG, e2, zmul, zero_add, e1,
    Matrix.trace_zero]
  have e3 : StdUnn.trA (0 : AE D) = 0 := map_zero _
  rw [e3, sub_zero, invOf_two_mul]
  rfl
end GlobalTheory.SWLink
